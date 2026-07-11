import * as THREE from 'three';
import { OrbitControls } from 'three/addons/controls/OrbitControls.js';
import Module from 'manifold-3d';

const $ = id => document.getElementById(id);

// ---------------------------------------------------------------------------
// Manifold CSG helpers. Every intermediate solid is tracked so its WASM
// memory can be freed after the mesh is extracted (Manifold objects live on
// the WASM heap, not in the JS garbage collector).
// ---------------------------------------------------------------------------
let M = null;   // manifold module (set after WASM load)
let SEG = 96;   // circle segments for the current rebuild

const tracked = [];
const tk = m => { tracked.push(m); return m; };
function freeAll() {
  for (const m of tracked) { try { m.delete(); } catch (e) { /* freed */ } }
  tracked.length = 0;
}

const cyl = (h, r1, r2 = r1) => tk(M.Manifold.cylinder(h, r1, r2, SEG, false));
const sph = r => tk(M.Manifold.sphere(r, SEG));
const cube = (x, y, z) => tk(M.Manifold.cube([x, y, z], true));
const rot = (m, v) => tk(m.rotate(v));
const tr = (m, v) => tk(m.translate(v));
const uni = arr => arr.reduce((a, b) => tk(a.add(b)));
const sub = (a, b) => tk(a.subtract(b));

// cylinder starting at p0, tilted phi degrees from +Z toward +X (XZ plane)
const dirCyl = (p0, phiDeg, len, r) => tr(rot(cyl(len, r), [0, phiDeg, 0]), p0);

// rotate + translate a list of solids into place
const place = (solids, rotV, trV) => solids.map(s => tr(rot(s, rotV), trV));

// ---------------------------------------------------------------------------
// Ports. A port is one pipe socket: the pipe (OD = D) slides sockDepth deep
// into a bore of radius rSock and stops on a shoulder that steps the bore
// down to rFlow. A 1.6 mm lead-in chamfer eases pipe insertion.
// Built along +Z with the open face at z = 0, body toward +Z; callers
// rotate/translate the pieces into place.
// ---------------------------------------------------------------------------
function portBoreZ(p) {
  return [
    tr(cyl(p.sock + 0.5, p.rSock), [0, 0, -0.5]),          // socket, shoulder at z = sock
    tr(cyl(1.6, p.rSock + 1.2, p.rSock), [0, 0, -0.05]),   // lead-in chamfer
  ];
}

// ---------------------------------------------------------------------------
// Fitting builders — all Z-up, base on the build plate (z = 0), mm units.
// solid = union(outer shells) - union(bores)
// ---------------------------------------------------------------------------
function buildReducer(pA, pB) {
  const mid = 5; // taper zone between the two shoulders
  const H = pA.sock + mid + pB.sock;
  const outer = [
    cyl(pA.sock + 0.01, pA.rOut),
    tr(cyl(mid + 0.02, pA.rOut, pB.rOut), [0, 0, pA.sock - 0.01]),
    tr(cyl(pB.sock, pB.rOut), [0, 0, pA.sock + mid]),
  ];
  const bores = [
    ...place(portBoreZ(pA), [0, 0, 0], [0, 0, 0]),
    tr(cyl(mid + 0.04, pA.rFlow, pB.rFlow), [0, 0, pA.sock - 0.02]),
    ...place(portBoreZ(pB), [180, 0, 0], [0, 0, H]),
  ];
  return sub(uni(outer), uni(bores));
}

function buildElbow(angleDeg, p) {
  const Rc = p.bendR;
  const aRad = angleDeg * Math.PI / 180;
  // bend centerline: starts at (0,0,sock) going +Z, curves toward +X
  const P = th => [Rc - Rc * Math.cos(th), 0, p.sock + Rc * Math.sin(th)];

  const outer = [cyl(p.sock + 0.01, p.rOut)];
  const bores = [...place(portBoreZ(p), [0, 0, 0], [0, 0, 0])];

  // bend: exact torus segment (revolved circle), placed so it starts at
  // (0,0,sock) heading +Z and ends at P(aRad) heading (sin a, 0, cos a).
  // The bore gets a couple extra degrees of sweep so its end cap runs past
  // the far socket's shoulder plane instead of just touching it — floating
  // point drift between the two independently-derived transforms otherwise
  // leaves a sliver of un-subtracted material right at that seam.
  const bendTube = (r, extraDeg = 0) => {
    const c0 = tk(M.CrossSection.circle(r, SEG));
    const cs = tk(c0.translate([Rc, 0]));
    const t = tk(M.Manifold.revolve(cs, SEG, angleDeg + extraDeg));
    return tr(rot(rot(t, [0, 0, 180]), [-90, 0, 0]), [Rc, 0, p.sock]);
  };
  outer.push(bendTube(p.rOut));
  bores.push(bendTube(p.rFlow, 2));

  // second socket: straight extension from the bend end
  const Pe = P(aRad);
  const dirE = [Math.sin(aRad), 0, Math.cos(aRad)];
  const baseE = [Pe[0] - dirE[0] * 0.01, 0, Pe[2] - dirE[2] * 0.01];
  outer.push(dirCyl(baseE, angleDeg, p.sock + 0.02, p.rOut));
  const face = [Pe[0] + dirE[0] * p.sock, 0, Pe[2] + dirE[2] * p.sock];
  bores.push(...place(portBoreZ(p), [0, angleDeg + 180, 0], face));

  return sub(uni(outer), uni(bores));
}

function buildTee(p) {
  const L = p.sock + p.rOut + 3; // center to each face
  const outer = [
    tr(rot(cyl(2 * L, p.rOut), [0, 90, 0]), [-L, 0, 0]), // main run along X
    cyl(L + 0.01, p.rOut),                               // branch up
  ];
  const bores = [
    tr(rot(cyl(2 * L + 2, p.rFlow), [0, 90, 0]), [-L - 1, 0, 0]), // through bore
    ...place(portBoreZ(p), [0, 90, 0], [-L, 0, 0]),
    ...place(portBoreZ(p), [0, -90, 0], [L, 0, 0]),
    cyl(L - p.sock + 0.02, p.rFlow),                              // branch bore
    ...place(portBoreZ(p), [180, 0, 0], [0, 0, L]),
  ];
  // stand on one main socket face: main run becomes vertical
  return tr(rot(sub(uni(outer), uni(bores)), [0, -90, 0]), [0, 0, L]);
}

function buildCorner(p) {
  const L = p.sock + p.rOut + 2; // center to each face
  const outer = [
    sph(p.rOut),
    cyl(L + 0.01, p.rOut),                    // +Z
    rot(cyl(L + 0.01, p.rOut), [0, 90, 0]),   // +X
    rot(cyl(L + 0.01, p.rOut), [-90, 0, 0]),  // +Y
  ];
  const ports = [
    { flowRot: [0, 0, 0],   boreRot: [180, 0, 0], boreTr: [0, 0, L] },
    { flowRot: [0, 90, 0],  boreRot: [0, -90, 0], boreTr: [L, 0, 0] },
    { flowRot: [-90, 0, 0], boreRot: [90, 0, 0],  boreTr: [0, L, 0] },
  ];
  const bores = [];
  for (const q of ports) {
    bores.push(rot(cyl(L - p.sock + 0.02, p.rFlow), q.flowRot));
    bores.push(...place(portBoreZ(p), q.boreRot, q.boreTr));
  }
  // flip so the fitting stands on the (former +Z) socket face
  return tr(rot(sub(uni(outer), uni(bores)), [180, 0, 0]), [0, 0, L]);
}

function buildCap(p, wall) {
  const H = p.sock + Math.max(wall, 2.5);
  const outer = [cyl(H, p.rOut)];
  const bores = place(portBoreZ(p), [180, 0, 0], [0, 0, H]);
  return sub(uni(outer), uni(bores));
}

// ---------------------------------------------------------------------------
// Parameters
// ---------------------------------------------------------------------------
function sizeVal(selId, numId) {
  const v = $(selId).value;
  return v === 'custom' ? +$(numId).value : +v;
}

const autoSockDepth = D => Math.round((0.5 * D + 6) * 2) / 2;

function readParams() {
  const type = $('type').value;
  const A = sizeVal('sizeA', 'customA');
  const B = type === 'reducer' ? sizeVal('sizeB', 'customB') : A;
  const clr = +$('clr').value;
  const wall = +$('wall').value;
  const shoulder = +$('shoulder').value;
  const autoSock = $('sockAuto').checked;
  const autoBend = $('bendAuto').checked;

  const mkPort = D => {
    const sock = autoSock ? autoSockDepth(D) : +$('sockDepth').value;
    return {
      D, sock,
      rSock: D / 2 + clr,
      rOut: D / 2 + clr + wall,
      rFlow: Math.max(D / 2 - shoulder, 1.5),
    };
  };
  const pA = mkPort(A), pB = mkPort(B);
  pA.bendR = autoBend ? Math.round(0.8 * A) : +$('bendR').value;

  // reflect auto values in the (disabled) inputs
  if (autoSock) $('sockDepth').value = pA.sock;
  if (autoBend) $('bendR').value = pA.bendR;

  return { type, A, B, clr, wall, shoulder, pA, pB };
}

function build(p) {
  switch (p.type) {
    case 'coupling': return buildReducer(p.pA, p.pA);
    case 'reducer':  return buildReducer(p.pA, p.pB);
    case 'elbow45':  return buildElbow(45, p.pA);
    case 'elbow90':  return buildElbow(90, p.pA);
    case 'tee':      return buildTee(p.pA);
    case 'corner':   return buildCorner(p.pA);
    case 'cap':      return buildCap(p.pA, p.wall);
  }
}

// ---------------------------------------------------------------------------
// Manifold mesh -> THREE geometry (non-indexed, flat normals for CAD look)
// ---------------------------------------------------------------------------
function meshToGeom(mesh) {
  let pos = mesh.vertProperties;
  if (mesh.numProp !== 3) {
    const n = pos.length / mesh.numProp;
    const out = new Float32Array(n * 3);
    for (let i = 0; i < n; i++) {
      out[i * 3] = pos[i * mesh.numProp];
      out[i * 3 + 1] = pos[i * mesh.numProp + 1];
      out[i * 3 + 2] = pos[i * mesh.numProp + 2];
    }
    pos = out;
  }
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(pos), 3));
  g.setIndex(new THREE.BufferAttribute(new Uint32Array(mesh.triVerts), 1));
  const ng = g.toNonIndexed();
  ng.computeVertexNormals();
  g.dispose();
  return ng;
}

// ---------------------------------------------------------------------------
// Binary STL export
// ---------------------------------------------------------------------------
function geomToSTL(g) {
  const pos = g.attributes.position;
  const triCount = pos.count / 3;
  const buf = new ArrayBuffer(84 + triCount * 50);
  const dv = new DataView(buf);
  dv.setUint32(80, triCount, true);
  let off = 84;
  const a = new THREE.Vector3(), b = new THREE.Vector3(), c = new THREE.Vector3();
  const n = new THREE.Vector3(), ab = new THREE.Vector3(), ac = new THREE.Vector3();
  for (let i = 0; i < pos.count; i += 3) {
    a.fromBufferAttribute(pos, i);
    b.fromBufferAttribute(pos, i + 1);
    c.fromBufferAttribute(pos, i + 2);
    ab.subVectors(b, a); ac.subVectors(c, a);
    n.crossVectors(ab, ac).normalize();
    for (const v of [n, a, b, c]) {
      dv.setFloat32(off, v.x, true);
      dv.setFloat32(off + 4, v.y, true);
      dv.setFloat32(off + 8, v.z, true);
      off += 12;
    }
    off += 2; // attribute byte count = 0
  }
  return buf;
}

function download(buf, name) {
  const blob = new Blob([buf], { type: 'application/octet-stream' });
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob);
  a.download = name;
  a.click();
  URL.revokeObjectURL(a.href);
}

// ---------------------------------------------------------------------------
// Three.js scene
// ---------------------------------------------------------------------------
const viewport = $('viewport');
const scene = new THREE.Scene();
scene.background = new THREE.Color(0x14171c);

const camera = new THREE.PerspectiveCamera(45, 1, 0.1, 2000);
camera.position.set(110, 90, 110);

const renderer = new THREE.WebGLRenderer({ antialias: true });
viewport.appendChild(renderer.domElement);

const controls = new OrbitControls(camera, renderer.domElement);
controls.enableDamping = true;

scene.add(new THREE.AmbientLight(0xffffff, 0.55));
const key = new THREE.DirectionalLight(0xffffff, 1.4);
key.position.set(80, 140, 60);
scene.add(key);
const fill = new THREE.DirectionalLight(0x88aaff, 0.4);
fill.position.set(-80, 40, -60);
scene.add(fill);

scene.add(new THREE.GridHelper(256, 32, 0x3a4250, 0x242a34));

// display group rotated so Z-up geometry renders Y-up
const group = new THREE.Group();
group.rotation.x = -Math.PI / 2;
scene.add(group);

const mat = new THREE.MeshStandardMaterial({ color: 0x8a95a5, roughness: 0.5, metalness: 0.15, side: THREE.DoubleSide });
const partMesh = new THREE.Mesh(new THREE.BufferGeometry(), mat);
group.add(partMesh);

let exportGeom = null;
let currentParams = null;
let lastFit = 0;

function fitView(bb) {
  const size = Math.max(bb.max.x - bb.min.x, bb.max.y - bb.min.y, bb.max.z - bb.min.z);
  // model is Z-up, display group rotates it Y-up: (x, y, z) -> (x, z, -y)
  controls.target.set(
    (bb.min.x + bb.max.x) / 2,
    (bb.min.z + bb.max.z) / 2,
    -(bb.min.y + bb.max.y) / 2);
  if (Math.abs(size - lastFit) / (lastFit || 1) > 0.3) {
    const d = size * 2.4 + 30;
    camera.position.sub(controls.target).setLength(d).add(controls.target);
    lastFit = size;
  }
}

// ---------------------------------------------------------------------------
// Info / warnings
// ---------------------------------------------------------------------------
const PRINT_TIPS = {
  coupling: 'Prints upright as-is — <b>no supports needed</b>.',
  reducer:  'Prints upright as-is — <b>no supports needed</b>.',
  cap:      'Prints closed-end down — <b>no supports needed</b>.',
  elbow45:  'Stands on one socket; the 45° arm is at the overhang limit — usually prints support-free.',
  elbow90:  'Stands on one socket; enable <b>tree supports</b> under the horizontal arm.',
  tee:      'Stands on one main socket; enable <b>tree supports</b> under the side branch.',
  corner:   'Stands on one socket; enable <b>tree supports</b> under the two horizontal arms.',
};

function infoHTML(p, geom, tris) {
  geom.computeBoundingBox();
  const bb = geom.boundingBox;
  const dims = `${(bb.max.x - bb.min.x).toFixed(1)} × ${(bb.max.y - bb.min.y).toFixed(1)} × ${(bb.max.z - bb.min.z).toFixed(1)} mm`;
  let html = `Socket A: <b>Ø${(2 * p.pA.rSock).toFixed(2)} × ${p.pA.sock} mm</b> — fits ${p.A} mm OD pipe<br>`;
  if (p.type === 'reducer') {
    html += `Socket B: <b>Ø${(2 * p.pB.rSock).toFixed(2)} × ${p.pB.sock} mm</b> — fits ${p.B} mm OD pipe<br>`;
  }
  if (p.type !== 'cap') {
    const fl = p.type === 'reducer'
      ? `Ø${(2 * p.pA.rFlow).toFixed(1)} → Ø${(2 * p.pB.rFlow).toFixed(1)}`
      : `Ø${(2 * p.pA.rFlow).toFixed(1)}`;
    html += `Flow bore: <b>${fl} mm</b><br>`;
  }
  html += `Body OD: <b>Ø${(2 * p.pA.rOut).toFixed(1)} mm</b><br>` +
    `Bounding box: <b>${dims}</b><br>` +
    `Mesh: ${tris.toLocaleString()} triangles<br><br>` +
    PRINT_TIPS[p.type];
  return html;
}

function validate(p) {
  const warns = [];
  if (p.wall < 2) warns.push('Wall under 2 mm — weak for anything load-bearing or wet.');
  if (p.clr < 0.1) warns.push('Clearance under 0.1 mm/side is usually too tight for printed sockets — the pipe may not fit.');
  if (p.clr > 0.4) warns.push('Clearance over 0.4 mm/side will be a sloppy fit — pipe will wobble in the socket.');
  if (p.type !== 'cap' && p.pA.rFlow <= 3) warns.push('Pipe stop shoulder nearly closes the bore — reduce it or use a bigger pipe.');
  if ((p.type === 'elbow45' || p.type === 'elbow90') && p.pA.bendR < p.pA.rFlow + 2)
    warns.push('Bend radius is very tight for this bore — increase it for a smooth passage.');
  if (p.type === 'reducer' && p.A === p.B) warns.push('Both sizes are equal — this is a straight coupling.');
  return warns;
}

// ---------------------------------------------------------------------------
// Rebuild
// ---------------------------------------------------------------------------
function rebuild() {
  if (!M) return;
  const p = readParams();
  currentParams = p;
  SEG = +$('res').value;

  // conditional controls
  $('sizeBRow').style.display = p.type === 'reducer' ? '' : 'none';
  $('customARow').style.display = $('sizeA').value === 'custom' ? '' : 'none';
  $('customBRow').style.display = (p.type === 'reducer' && $('sizeB').value === 'custom') ? '' : 'none';
  const isElbow = p.type === 'elbow45' || p.type === 'elbow90';
  $('bendRow').style.display = isElbow ? '' : 'none';
  $('bendAutoRow').style.display = isElbow ? '' : 'none';
  $('shoulderRow').style.display = p.type === 'cap' ? 'none' : '';
  $('sockDepth').disabled = $('sockAuto').checked;
  $('bendR').disabled = $('bendAuto').checked;

  const t0 = performance.now();
  const solid = build(p);
  const full = meshToGeom(solid.getMesh());

  let dispGeom = full;
  if ($('cutaway').checked) {
    const cut = sub(solid, tr(cube(1000, 1000, 1000), [0, -500, 0]));
    dispGeom = meshToGeom(cut.getMesh());
  }
  freeAll();

  if (exportGeom && exportGeom !== partMesh.geometry) exportGeom.dispose();
  if (partMesh.geometry !== dispGeom) partMesh.geometry.dispose();
  exportGeom = full;
  partMesh.geometry = dispGeom;

  full.computeBoundingBox();
  fitView(full.boundingBox);

  $('info').innerHTML = infoHTML(p, full, full.attributes.position.count / 3) +
    `<br><span style="color:#7c8695">CSG rebuild: ${(performance.now() - t0).toFixed(0)} ms</span>`;
  $('warnings').innerHTML = validate(p).map(w => `<div class="warn">⚠ ${w}</div>`).join('');
}

let rebuildTimer = null;
function queueRebuild() {
  clearTimeout(rebuildTimer);
  rebuildTimer = setTimeout(rebuild, 120);
}

// ---------------------------------------------------------------------------
// Wiring
// ---------------------------------------------------------------------------
for (const id of ['type', 'sizeA', 'sizeB', 'res']) $(id).addEventListener('change', rebuild);
for (const id of ['customA', 'customB', 'clr', 'wall', 'shoulder', 'sockDepth', 'bendR']) {
  $(id).addEventListener('input', queueRebuild);
}
for (const id of ['sockAuto', 'bendAuto', 'cutaway']) $(id).addEventListener('change', rebuild);

$('dl').addEventListener('click', () => {
  if (!exportGeom) return;
  const p = currentParams;
  const name = p.type === 'reducer' ? `reducer_${p.A}-${p.B}mm` : `${p.type}_${p.A}mm`;
  download(geomToSTL(exportGeom), `${name}.stl`);
});

function resize() {
  const w = viewport.clientWidth, h = viewport.clientHeight;
  camera.aspect = w / h;
  camera.updateProjectionMatrix();
  renderer.setSize(w, h);
  renderer.setPixelRatio(window.devicePixelRatio);
}
window.addEventListener('resize', resize);
resize();

renderer.setAnimationLoop(() => {
  controls.update();
  renderer.render(scene, camera);
});

// debug handle for automated checks
window.__dbg = {
  get M() { return M; },
  mat, partMesh, renderer, THREE,
  get geom() { return exportGeom; },
  get params() { return currentParams; },
  get tris() { return exportGeom ? exportGeom.attributes.position.count / 3 : 0; },
  stlBytes() { return exportGeom ? geomToSTL(exportGeom).byteLength : 0; },
  rebuild,
};

// ---------------------------------------------------------------------------
// Boot: load the Manifold WASM engine, then build the first fitting
// ---------------------------------------------------------------------------
try {
  const wasm = await Module();
  if (wasm.setup) wasm.setup();
  M = wasm;
  rebuild();
} catch (e) {
  $('info').innerHTML = `<span style="color:#f0c674">Failed to load the geometry engine (WASM): ${e.message}. Check the internet connection and reload.</span>`;
  console.error(e);
}
