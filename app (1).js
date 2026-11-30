"use strict";

/* ====================================================================
   EDIT THIS TEXT to change the problem the page loads by default.
   Line 1 starts with Maximize or Minimize. Every other line is a
   constraint. All variables are nonnegative integers.
   Write variables as x1, x2, x3 and so on.
   ==================================================================== */
const DEFAULT_PROBLEM = [
  "Maximize 8x1 + 11x2",
  "5x1 + 7x2 <= 40",
  "4x1 + 2x2 <= 24"
].join("\n");

/* ====================================================================
   PART 1. CORE LOGIC (no DOM code here, so it can be tested alone)
   ==================================================================== */

const EPS = 1e-9;        // simplex tolerance
const INT_TOL = 1e-6;    // a value this close to an integer counts as an integer
const CMP_TOL = 1e-7;    // tolerance when comparing objective values
const NODE_LIMIT = 3000; // safety stop

/* ---------- number formatting ---------- */

function subscript(k) {
  return String(k).replace(/\d/g, d => "\u2080\u2081\u2082\u2083\u2084\u2085\u2086\u2087\u2088\u2089"[d]);
}
function varName(j) { return "x" + subscript(j + 1); }

function decStr(v, p) {
  const r = Number(v.toFixed(p === undefined ? 3 : p));
  return String(r === 0 ? 0 : r);
}
function fracStr(v) {
  if (Math.abs(v - Math.round(v)) < 1e-7) return null;
  const a = Math.abs(v);
  for (let d = 2; d <= 240; d++) {
    const n = Math.round(a * d);
    if (Math.abs(a - n / d) < 1e-7) return (v < 0 ? "-" : "") + n + "/" + d;
  }
  return null;
}
// "9/4 (2.25)" or "3"
function valStr(v) {
  const f = fracStr(v);
  return f ? f + " (" + decStr(v) + ")" : decStr(v);
}

/* ---------- problem parser ---------- */

function normalizeText(s) {
  return s
    .replace(/[\u2212\u2013\u2014]/g, "-")
    .replace(/\u2264|\u2A7D|=</g, "<=")
    .replace(/\u2265|\u2A7E|=>/g, ">=")
    .replace(/<(?!=)/g, "<=")
    .replace(/>(?!=)/g, ">=")
    .replace(/[\u00D7\u00B7]/g, "*")
    .replace(/[\u2080-\u2089]/g, ch => String(ch.charCodeAt(0) - 0x2080));
}

function parseNumber(str) {
  if (str.indexOf("/") >= 0) {
    const [a, b] = str.split("/");
    return parseFloat(a) / parseFloat(b);
  }
  return parseFloat(str);
}

// Turns "3x1 - 2x2 + 5" into { coef: {0: 3, 1: -2}, konst: 5 }
function parseExpr(str) {
  const s = str.replace(/\s+/g, "");
  if (!s) throw new Error("An expression is empty.");
  const terms = s.match(/[+-]?[^+-]+/g);
  if (!terms || terms.join("") !== s) throw new Error("Could not read the expression \"" + str.trim() + "\".");
  const coef = {};
  let konst = 0;
  for (const t of terms) {
    const sign = t[0] === "-" ? -1 : 1;
    const body = t.replace(/^[+-]/, "");
    const m = body.match(/^(\d*\.?\d*(?:\/\d+)?)\*?(?:x(\d+))?$/i);
    if (!m || body === "" || (m[1] === "" && m[2] === undefined)) {
      throw new Error("Could not read the term \"" + t + "\". Use forms like 3x1, -x2 or 7.");
    }
    const value = m[1] === "" ? 1 : parseNumber(m[1]);
    if (!isFinite(value)) throw new Error("Could not read the number in \"" + t + "\".");
    if (m[2] !== undefined) {
      const idx = parseInt(m[2], 10) - 1;
      if (idx < 0) throw new Error("Variables start at x1.");
      coef[idx] = (coef[idx] || 0) + sign * value;
    } else {
      konst += sign * value;
    }
  }
  return { coef, konst };
}

function parseProblem(text) {
  const lines = normalizeText(text).split(/\n|;/).map(l => l.trim()).filter(Boolean);
  if (!lines.length) throw new Error("Type a problem first.");

  const om = lines[0].match(/^(maximize|maximise|minimize|minimise|max|min)\s*:?\s*(?:z\s*=\s*)?(.*)$/i);
  if (!om) throw new Error("The first line must start with Maximize or Minimize.");
  const sense = /^max/i.test(om[1]) ? "max" : "min";
  const obj = parseExpr(om[2]);

  const raw = [];
  for (let i = 1; i < lines.length; i++) {
    let line = lines[i].replace(/^(s\.?\s?t\.?|subject\s+to)\s*:?\s*/i, "").trim();
    if (!line) continue;
    const compact = line.replace(/\s+/g, "");
    const hasOp = /(<=|>=|=)/.test(compact);
    if (!hasOp && /integer|int\b|nonneg|binary/i.test(line)) continue;
    if (/^(x\d+,?)+>=0/i.test(compact)) continue; // nonnegativity line
    const om2 = line.match(/(<=|>=|=)/);
    if (!om2) throw new Error("Constraint \"" + line + "\" needs <=, >= or =.");
    const left = parseExpr(line.slice(0, om2.index));
    const right = parseExpr(line.slice(om2.index + om2[0].length));
    raw.push({ left, right, sense: om2[0] });
  }
  if (!raw.length) throw new Error("Add at least one constraint.");

  let maxIdx = -1;
  const scan = e => Object.keys(e.coef).forEach(k => { maxIdx = Math.max(maxIdx, +k); });
  scan(obj);
  raw.forEach(r => { scan(r.left); scan(r.right); });
  const n = maxIdx + 1;
  if (n < 1) throw new Error("No variables found. Name them x1, x2 and so on.");
  if (n > 8) throw new Error("This tool supports up to 8 variables.");
  if (raw.length > 30) throw new Error("This tool supports up to 30 constraints.");

  const vec = e => { const a = new Array(n).fill(0); Object.keys(e.coef).forEach(k => { a[+k] = e.coef[k]; }); return a; };
  const cOrig = vec(obj);
  const cons = raw.map(r => {
    const a = vec(r.left).map((v, j) => v - (r.right.coef[j] || 0));
    return { a, sense: r.sense, rhs: r.right.konst - r.left.konst };
  });
  return {
    sense,
    n,
    cOrig,
    c: sense === "min" ? cOrig.map(v => -v) : cOrig, // internal form is always maximize
    objConst: obj.konst,
    cons,
    text
  };
}

// internal maximize value to the value shown to the user
function dispObj(problem, zmax) {
  return (problem.sense === "min" ? -zmax : zmax) + problem.objConst;
}

/* ---------- LP solver: two phase simplex, exact enough for small problems ---------- */

// maximize c.x subject to rows (a.x sense rhs), x >= 0
function solveLP(c, rows) {
  const n = c.length;
  const R = rows.map(r => {
    let a = r.a.slice(), rhs = r.rhs, sense = r.sense;
    if (rhs < 0) {
      a = a.map(v => -v);
      rhs = -rhs;
      sense = sense === "<=" ? ">=" : sense === ">=" ? "<=" : "=";
    }
    return { a, rhs, sense };
  });

  let nSlack = 0, nArt = 0;
  R.forEach(r => { if (r.sense !== "=") nSlack++; if (r.sense !== "<=") nArt++; });
  const N = n + nSlack + nArt;
  const T = [], basis = [], artCols = [];
  let sc = n, ac = n + nSlack;
  R.forEach(r => {
    const row = new Array(N + 1).fill(0);
    r.a.forEach((v, j) => { row[j] = v; });
    row[N] = r.rhs;
    if (r.sense === "<=") { row[sc] = 1; basis.push(sc); sc++; }
    else if (r.sense === ">=") { row[sc] = -1; sc++; row[ac] = 1; basis.push(ac); artCols.push(ac); ac++; }
    else { row[ac] = 1; basis.push(ac); artCols.push(ac); ac++; }
    T.push(row);
  });
  const isArt = new Array(N).fill(false);
  artCols.forEach(j => { isArt[j] = true; });

  function pivot(obj, r, col) {
    const p = T[r][col];
    for (let k = 0; k <= N; k++) T[r][k] /= p;
    for (let i = 0; i < T.length; i++) {
      if (i === r) continue;
      const f = T[i][col];
      if (f !== 0) for (let k = 0; k <= N; k++) T[i][k] -= f * T[r][k];
    }
    const fo = obj[col];
    if (fo !== 0) for (let k = 0; k <= N; k++) obj[k] -= fo * T[r][k];
    basis[r] = col;
  }

  // Bland's rule, so it never cycles
  function run(obj, allowed) {
    for (let it = 0; it < 20000; it++) {
      let col = -1;
      for (let j = 0; j < N; j++) if (allowed(j) && obj[j] < -EPS) { col = j; break; }
      if (col < 0) return "optimal";
      let row = -1, best = Infinity;
      for (let i = 0; i < T.length; i++) {
        if (T[i][col] > EPS) {
          const ratio = T[i][N] / T[i][col];
          if (ratio < best - 1e-12 || (Math.abs(ratio - best) <= 1e-12 && basis[i] < basis[row])) {
            best = ratio; row = i;
          }
        }
      }
      if (row < 0) return "unbounded";
      pivot(obj, row, col);
    }
    return "unbounded";
  }

  // Phase I
  if (artCols.length) {
    const obj1 = new Array(N + 1).fill(0);
    artCols.forEach(j => { obj1[j] = 1; });
    for (let i = 0; i < T.length; i++) {
      if (isArt[basis[i]]) for (let k = 0; k <= N; k++) obj1[k] -= T[i][k];
    }
    run(obj1, () => true);
    if (obj1[N] < -1e-7) return { status: "infeasible" };
    for (let i = 0; i < T.length; i++) {
      if (isArt[basis[i]]) {
        for (let j = 0; j < N; j++) {
          if (!isArt[j] && Math.abs(T[i][j]) > 1e-9) { pivot(obj1, i, j); break; }
        }
      }
    }
  }

  // Phase II
  const obj = new Array(N + 1).fill(0);
  for (let j = 0; j < n; j++) obj[j] = -c[j];
  for (let i = 0; i < T.length; i++) {
    const f = obj[basis[i]];
    if (f !== 0) for (let k = 0; k <= N; k++) obj[k] -= f * T[i][k];
  }
  const st = run(obj, j => !isArt[j]);
  if (st === "unbounded") return { status: "unbounded" };

  const x = new Array(n).fill(0);
  for (let i = 0; i < T.length; i++) if (basis[i] < n) x[basis[i]] = T[i][N];
  for (let j = 0; j < n; j++) if (Math.abs(x[j]) < 1e-9) x[j] = 0;
  let z = 0;
  for (let j = 0; j < n; j++) z += c[j] * x[j];
  return { status: "optimal", x, z };
}

/* ---------- Branch and Bound engine (written from scratch) ---------- */

function makeNode(id, parent, depth, label, cons, parentBound) {
  return {
    id, parent, depth, label, cons, parentBound,
    status: "pending",   // pending, branched, integer, infeasible, pruned, unbounded
    lp: null,            // { x: [...], z: internal maximize value }
    children: [],
    branchVar: null,
    branchVal: null,
    order: null,         // the order in which the node was processed
    improved: false
  };
}

function newState() {
  return {
    nodes: [makeNode(0, null, 0, "Root", [], null)],
    active: [0],
    incumbent: null,     // { z, x, nodeId } in internal maximize form
    explored: 0,
    steps: 0,
    log: [],
    selected: 0,
    done: false,
    error: null
  };
}

function pickNode(s, rule) {
  if (rule === "bfs") return s.active.shift();
  if (rule === "best") {
    const bound = id => { const b = s.nodes[id].parentBound; return b === null ? Infinity : b; };
    let bi = 0;
    for (let i = 1; i < s.active.length; i++) if (bound(s.active[i]) > bound(s.active[bi])) bi = i;
    return s.active.splice(bi, 1)[0];
  }
  return s.active.pop(); // depth first
}

function pickBranchVar(x, rule) {
  let best = -1, bestScore = -1;
  for (let j = 0; j < x.length; j++) {
    const f = x[j] - Math.floor(x[j]);
    if (f < INT_TOL || f > 1 - INT_TOL) continue;
    if (rule !== "most") return j;           // first fractional variable
    const score = Math.min(f, 1 - f);         // closest to .5 is the most fractional
    if (score > bestScore + 1e-12) { best = j; bestScore = score; }
  }
  return best;
}

function allConstraints(problem, node) {
  return problem.cons.concat(node.cons);
}

// Process one node. Mutates the state s.
function doStep(problem, s, opts) {
  if (s.done) return;
  const id = pickNode(s, opts.nodeRule);
  const node = s.nodes[id];
  s.steps++;
  s.selected = id;
  const tag = "Step " + s.steps + ", Node " + id;

  const res = solveLP(problem.c, allConstraints(problem, node));
  s.explored++;
  node.order = s.explored;

  if (res.status === "infeasible") {
    node.status = "infeasible";
    s.log.push(tag + " (" + node.label + "). The LP has no feasible solution. Pruned by infeasibility.");
  } else if (res.status === "unbounded") {
    node.status = "unbounded";
    s.done = true;
    s.error = "The LP relaxation is unbounded, so Branch and Bound cannot proceed. Add constraints that bound the problem.";
    s.log.push(tag + ". The LP is unbounded. Stopped.");
  } else {
    node.lp = { x: res.x, z: res.z };
    const zShow = decStr(dispObj(problem, res.z));
    const xShow = "(" + res.x.map(v => decStr(v)).join(", ") + ")";
    if (s.incumbent && res.z <= s.incumbent.z + CMP_TOL) {
      node.status = "pruned";
      s.log.push(tag + " (" + node.label + "). LP solution " + xShow + ", z = " + zShow +
        ". This is not better than the incumbent " + decStr(dispObj(problem, s.incumbent.z)) + ". Pruned by bound.");
    } else {
      const j = pickBranchVar(res.x, opts.branchRule);
      if (j < 0) {
        const xi = res.x.map(v => Math.round(v));
        let zi = 0;
        for (let k = 0; k < xi.length; k++) zi += problem.c[k] * xi[k];
        node.status = "integer";
        node.lp = { x: xi, z: zi };
        node.improved = true;
        s.incumbent = { z: zi, x: xi, nodeId: id };
        s.log.push(tag + " (" + node.label + "). LP solution " + "(" + xi.join(", ") + ")" + ", z = " +
          decStr(dispObj(problem, zi)) + ". All values are integers. New incumbent.");
      } else {
        const v = res.x[j];
        const lo = Math.floor(v), hi = lo + 1;
        node.status = "branched";
        node.branchVar = j;
        node.branchVal = v;
        const unit = new Array(problem.n).fill(0);
        unit[j] = 1;
        const left = makeNode(s.nodes.length, id, node.depth + 1, varName(j) + " \u2264 " + lo,
          node.cons.concat([{ a: unit.slice(), sense: "<=", rhs: lo }]), res.z);
        s.nodes.push(left);
        const right = makeNode(s.nodes.length, id, node.depth + 1, varName(j) + " \u2265 " + hi,
          node.cons.concat([{ a: unit.slice(), sense: ">=", rhs: hi }]), res.z);
        s.nodes.push(right);
        node.children = [left.id, right.id];
        if (opts.nodeRule === "dfs") s.active.push(right.id, left.id); // left is popped first
        else s.active.push(left.id, right.id);
        s.log.push(tag + " (" + node.label + "). LP solution " + xShow + ", z = " + zShow + ". " +
          varName(j) + " = " + valStr(v) + " is fractional. Branch into Node " + left.id + " (" +
          left.label + ") and Node " + right.id + " (" + right.label + ").");
      }
    }
  }

  if (!s.done && s.active.length === 0) {
    s.done = true;
    s.log.push(s.incumbent
      ? "Done. No active nodes are left, so the incumbent is optimal."
      : "Done. No active nodes are left and no integer solution was found.");
  }
  if (!s.done && s.nodes.length > NODE_LIMIT) {
    s.done = true;
    s.error = "Stopped after " + NODE_LIMIT + " nodes to protect your browser.";
  }
}

if (typeof module !== "undefined") {
  module.exports = { parseProblem, solveLP, newState, doStep, dispObj, allConstraints, valStr, decStr };
}

/* ====================================================================
   PART 2. USER INTERFACE
   ==================================================================== */

if (typeof document !== "undefined") {
  (function ui() {
    const $ = id => document.getElementById(id);
    const esc = s => String(s).replace(/[&<>"]/g, ch => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[ch]));

    let problem = null;
    let state = null;
    let history = [];
    let timer = null;
    let plotMax = 10;

    const NODE_W = 152, NODE_H = 68, GAP_X = 20, GAP_Y = 58, PAD = 24;
    const STATUS_LABEL = {
      pending: "waiting", branched: "fractional", integer: "integer",
      infeasible: "infeasible", pruned: "pruned", unbounded: "unbounded"
    };

    function opts() {
      return { nodeRule: $("nodeRule").value, branchRule: $("branchRule").value };
    }

    /* ---------- loading ---------- */

    function showError(msg) {
      const el = $("problemError");
      el.textContent = msg || "";
      el.hidden = !msg;
    }

    function load() {
      stopPlay();
      let p;
      try { p = parseProblem($("problemInput").value); }
      catch (e) { showError(e.message); return; }
      showError("");
      problem = p;
      plotMax = computePlotMax();
      renderProblem();
      renderRelaxation();
      resetRun();
    }

    function resetRun() {
      stopPlay();
      state = newState();
      history = [];
      render(false);
    }

    /* ---------- section 1 and 2 ---------- */

    function exprText(a) {
      let out = "";
      a.forEach((v, j) => {
        if (Math.abs(v) < 1e-12) return;
        const mag = Math.abs(v);
        const coef = Math.abs(mag - 1) < 1e-12 ? "" : (fracStr(mag) || decStr(mag, 4));
        if (out === "") out += (v < 0 ? "\u2212" : "") + coef + varName(j);
        else out += (v < 0 ? " \u2212 " : " + ") + coef + varName(j);
      });
      return out || "0";
    }

    function renderProblem() {
      const objTxt = exprText(problem.cOrig) + (problem.objConst ? (problem.objConst > 0 ? " + " : " \u2212 ") + decStr(Math.abs(problem.objConst)) : "");
      const sym = { "<=": "\u2264", ">=": "\u2265", "=": "=" };
      const vars = Array.from({ length: problem.n }, (_, j) => varName(j)).join(", ");
      let html = '<div class="math"><div><strong>' + (problem.sense === "max" ? "Maximize" : "Minimize") +
        "</strong> &nbsp; z = " + esc(objTxt) + "</div>" +
        "<div><strong>Subject to</strong></div>";
      problem.cons.forEach(c => {
        html += '<div class="indent">' + esc(exprText(c.a)) + " " + sym[c.sense] + " " + esc(fracStr(c.rhs) || decStr(c.rhs, 4)) + "</div>";
      });
      html += '<div class="indent">' + esc(vars) + " \u2265 0 and integer</div></div>";
      $("problemView").innerHTML = html;
    }

    function renderRelaxation() {
      const res = solveLP(problem.c, problem.cons);
      let html = "";
      if (res.status === "infeasible") {
        html = "<p>The LP relaxation is infeasible, so the integer problem is infeasible too.</p>";
      } else if (res.status === "unbounded") {
        html = "<p>The LP relaxation is unbounded. Add constraints that bound the feasible region.</p>";
      } else {
        const z = dispObj(problem, res.z);
        html = "<p>Drop the integer requirement and solve the remaining linear program. This is the root node of the search tree.</p>" +
          '<table class="kv"><tbody>' +
          res.x.map((v, j) => "<tr><th>" + varName(j) + "</th><td>" + esc(valStr(v)) + (isInt(v) ? "" : ' <span class="tag frac">fractional</span>') + "</td></tr>").join("") +
          "<tr><th>z</th><td>" + esc(valStr(z)) + "</td></tr></tbody></table>" +
          "<p>This value is " + (problem.sense === "max" ? "an upper" : "a lower") + " bound on the best integer solution." +
          (res.x.every(isInt) ? " Every value is already an integer, so the root node solves the integer problem." : "") + "</p>";
      }
      $("relaxView").innerHTML = html;
    }

    function isInt(v) { return Math.abs(v - Math.round(v)) <= INT_TOL; }

    /* ---------- controls ---------- */

    function stepOnce() {
      if (!state || state.done) return false;
      if (history.length < 3000) history.push(structuredClone(state));
      doStep(problem, state, opts());
      render(true);
      return true;
    }
    function stepBack() {
      stopPlay();
      if (!history.length) return;
      state = history.pop();
      render(true);
    }
    function runToEnd() {
      stopPlay();
      let guard = 0;
      while (state && !state.done && guard++ < NODE_LIMIT + 5) {
        if (history.length < 3000) history.push(structuredClone(state));
        doStep(problem, state, opts());
      }
      render(false);
    }
    function togglePlay() {
      if (timer) { stopPlay(); return; }
      if (state.done) return;
      $("playBtn").textContent = "Pause";
      timer = setInterval(() => { if (!stepOnce()) stopPlay(); }, +$("speed").value);
    }
    function stopPlay() {
      if (timer) { clearInterval(timer); timer = null; }
      const b = $("playBtn");
      if (b) b.textContent = "Play";
    }

    /* ---------- rendering ---------- */

    function render(scrollToSelected) {
      $("backBtn").disabled = history.length === 0;
      $("stepBtn").disabled = state.done;
      $("playBtn").disabled = state.done;
      $("endBtn").disabled = state.done;
      renderStats();
      renderTree(scrollToSelected);
      renderDetails();
      renderPlot();
      renderLog();
      renderResults();
    }

    function renderStats() {
      const c = { integer: 0, pruned: 0, infeasible: 0 };
      state.nodes.forEach(n => { if (c[n.status] !== undefined) c[n.status]++; });
      const inc = state.incumbent ? decStr(dispObj(problem, state.incumbent.z)) : "none yet";
      const chips = [
        ["Nodes explored", state.explored],
        ["Nodes created", state.nodes.length],
        ["Active nodes", state.active.length],
        ["Incumbent z", inc],
        ["Integer solutions", c.integer],
        ["Pruned by bound", c.pruned],
        ["Infeasible", c.infeasible]
      ];
      $("stats").innerHTML = chips.map(([k, v]) => '<div class="chip"><span>' + k + "</span><strong>" + esc(v) + "</strong></div>").join("");
    }

    function layout() {
      const pos = {};
      let leaf = 0, maxDepth = 0;
      (function walk(id) {
        const n = state.nodes[id];
        maxDepth = Math.max(maxDepth, n.depth);
        if (!n.children.length) { pos[id] = leaf++; return; }
        n.children.forEach(walk);
        const xs = n.children.map(c => pos[c]);
        pos[id] = (Math.min.apply(null, xs) + Math.max.apply(null, xs)) / 2;
      })(0);
      return { pos, leaves: leaf, maxDepth };
    }

    function renderTree(scrollToSelected) {
      const L = layout();
      const W = PAD * 2 + L.leaves * (NODE_W + GAP_X) - GAP_X;
      const H = PAD * 2 + (L.maxDepth + 1) * NODE_H + L.maxDepth * GAP_Y;
      const cx = id => PAD + L.pos[id] * (NODE_W + GAP_X) + NODE_W / 2;
      const ty = id => PAD + state.nodes[id].depth * (NODE_H + GAP_Y);

      let edges = "", boxes = "";
      state.nodes.forEach(n => {
        if (n.parent !== null) {
          const x1 = cx(n.parent), y1 = ty(n.parent) + NODE_H, x2 = cx(n.id), y2 = ty(n.id);
          edges += '<line class="edge" x1="' + x1 + '" y1="' + y1 + '" x2="' + x2 + '" y2="' + y2 + '"/>' +
            '<text class="edge-label" x="' + ((x1 + x2) / 2) + '" y="' + ((y1 + y2) / 2 + 4) + '" text-anchor="middle">' + esc(n.label) + "</text>";
        }
      });
      const incId = state.incumbent ? state.incumbent.nodeId : -1;
      state.nodes.forEach(n => {
        const x = cx(n.id) - NODE_W / 2, y = ty(n.id);
        let l3 = "", l4 = "";
        if (n.lp) {
          l3 = "z = " + decStr(dispObj(problem, n.lp.z));
          l4 = "x = (" + n.lp.x.map(v => decStr(v, 2)).join(", ") + ")";
          if (l4.length > 24) l4 = l4.slice(0, 23) + "\u2026)";
        } else if (n.status === "infeasible") {
          l3 = "no feasible point";
        } else {
          l3 = "not solved yet";
        }
        const cls = "node " + n.status + (n.id === state.selected ? " selected" : "") + (n.id === incId ? " best" : "");
        boxes += '<g class="' + cls + '" data-id="' + n.id + '" tabindex="0">' +
          '<rect x="' + x + '" y="' + y + '" width="' + NODE_W + '" height="' + NODE_H + '" rx="10"/>' +
          '<text class="t1" x="' + (x + 10) + '" y="' + (y + 18) + '">Node ' + n.id + (n.id === incId ? " \u2605" : "") + "</text>" +
          '<text class="t2" x="' + (x + NODE_W - 10) + '" y="' + (y + 18) + '" text-anchor="end">' + STATUS_LABEL[n.status] + "</text>" +
          '<text class="t3" x="' + (x + 10) + '" y="' + (y + 40) + '">' + esc(l3) + "</text>" +
          '<text class="t3" x="' + (x + 10) + '" y="' + (y + 58) + '">' + esc(l4) + "</text></g>";
      });
      const svg = $("tree");
      svg.setAttribute("width", W);
      svg.setAttribute("height", H);
      svg.setAttribute("viewBox", "0 0 " + W + " " + H);
      svg.innerHTML = edges + boxes;
      if (scrollToSelected) {
        const wrap = $("treeWrap");
        const target = cx(state.selected) - wrap.clientWidth / 2;
        wrap.scrollLeft = Math.max(0, target);
      }
    }

    function constraintLines(node) {
      if (!node.cons.length) return "<li>No branching constraints (this is the root).</li>";
      return node.cons.map(c => "<li>" + esc(exprText(c.a) + " " + (c.sense === "<=" ? "\u2264" : "\u2265") + " " + c.rhs) + "</li>").join("");
    }

    function renderDetails() {
      const n = state.nodes[state.selected];
      let html = "<h3>Node " + n.id + " <span class=\"tag " + n.status + "\">" + STATUS_LABEL[n.status] + "</span></h3>";
      html += "<p class=\"muted\">Branching decisions on the path from the root</p><ul>" + constraintLines(n) + "</ul>";
      if (n.lp) {
        html += '<table class="kv"><tbody>' +
          n.lp.x.map((v, j) => "<tr><th>" + varName(j) + "</th><td>" + esc(valStr(v)) + "</td></tr>").join("") +
          "<tr><th>z</th><td>" + esc(valStr(dispObj(problem, n.lp.z))) + "</td></tr></tbody></table>";
      }
      let why = "";
      const inc = state.incumbent ? decStr(dispObj(problem, state.incumbent.z)) : null;
      if (n.status === "pending") why = "This node is waiting in the active list. Press Step to process the next node chosen by your selection rule.";
      if (n.status === "branched") why = varName(n.branchVar) + " = " + valStr(n.branchVal) + " is fractional, so the node splits into Node " + n.children[0] + " (" + state.nodes[n.children[0]].label + ") and Node " + n.children[1] + " (" + state.nodes[n.children[1]].label + ").";
      if (n.status === "integer") why = "Every variable is an integer, so this is a feasible integer solution." + (n.id === (state.incumbent && state.incumbent.nodeId) ? " It is the current best (the incumbent)." : " It was an incumbent when found, and a better one replaced it later.");
      if (n.status === "infeasible") why = "The LP at this node has no feasible solution, so nothing below it can be feasible. The node is pruned by infeasibility.";
      if (n.status === "pruned") why = "The LP value here is not better than the incumbent" + (inc ? " (" + inc + ")" : "") + ". Nothing below this node can beat the incumbent, so the node is pruned by bound.";
      if (n.status === "unbounded") why = "The LP at this node is unbounded.";
      html += "<p>" + esc(why) + "</p>";
      if (n.order) html += '<p class="muted">Processed ' + n.order + (n.order === 1 ? "st" : n.order === 2 ? "nd" : n.order === 3 ? "rd" : "th") + ".</p>";
      $("details").innerHTML = html;
    }

    /* ---------- feasible region plot (two variables only) ---------- */

    function clipPoly(poly, a, rhs, sense) {
      const side = p => {
        const v = a[0] * p[0] + a[1] * p[1];
        return sense === "<=" ? rhs - v : v - rhs;
      };
      const out = [];
      for (let i = 0; i < poly.length; i++) {
        const cur = poly[i], nxt = poly[(i + 1) % poly.length];
        const sc = side(cur), sn = side(nxt);
        if (sc >= -1e-12) out.push(cur);
        if ((sc > 1e-12 && sn < -1e-12) || (sc < -1e-12 && sn > 1e-12)) {
          const t = sc / (sc - sn);
          out.push([cur[0] + t * (nxt[0] - cur[0]), cur[1] + t * (nxt[1] - cur[1])]);
        }
      }
      return out;
    }

    function region(rows, box) {
      let poly = [[0, 0], [box, 0], [box, box], [0, box]];
      for (const r of rows) {
        if (!poly.length) break;
        if (r.sense === "=") {
          poly = clipPoly(poly, r.a, r.rhs, "<=");
          if (poly.length) poly = clipPoly(poly, r.a, r.rhs, ">=");
        } else poly = clipPoly(poly, r.a, r.rhs, r.sense);
      }
      return poly;
    }

    function computePlotMax() {
      if (problem.n !== 2) return 10;
      const poly = region(problem.cons, 10000);
      if (!poly.length) return 10;
      const m = Math.max.apply(null, poly.map(p => Math.max(p[0], p[1])));
      if (m >= 5000) return 10;
      return Math.max(4, Math.ceil(m * 1.12));
    }

    function renderPlot() {
      const box = $("plotBox");
      if (problem.n !== 2) {
        box.hidden = true;
        return;
      }
      box.hidden = false;
      const node = state.nodes[state.selected];
      const S = 400, M = 40, M2 = plotMax;
      const sx = v => M + v / M2 * (S - 2 * M);
      const sy = v => S - M - v / M2 * (S - 2 * M);
      const rows = allConstraints(problem, node);
      const nodePoly = region(rows, M2);
      const rootPoly = region(problem.cons, M2);
      const path = poly => poly.length ? "M" + poly.map(p => sx(p[0]).toFixed(1) + " " + sy(p[1]).toFixed(1)).join(" L") + " Z" : "";

      let g = "";
      const step = M2 <= 10 ? 1 : M2 <= 24 ? 2 : M2 <= 60 ? 5 : 10;
      for (let t = 0; t <= M2; t += step) {
        g += '<line class="grid" x1="' + sx(t) + '" y1="' + sy(0) + '" x2="' + sx(t) + '" y2="' + sy(M2) + '"/>';
        g += '<line class="grid" x1="' + sx(0) + '" y1="' + sy(t) + '" x2="' + sx(M2) + '" y2="' + sy(t) + '"/>';
        g += '<text class="tick" x="' + sx(t) + '" y="' + (sy(0) + 16) + '" text-anchor="middle">' + t + "</text>";
        g += '<text class="tick" x="' + (sx(0) - 8) + '" y="' + (sy(t) + 4) + '" text-anchor="end">' + t + "</text>";
      }
      g += '<path class="root-region" d="' + path(rootPoly) + '"/>';
      g += '<path class="node-region" d="' + path(nodePoly) + '"/>';

      if (M2 <= 39) {
        const ok = (rowsList, x, y) => rowsList.every(r => {
          const v = r.a[0] * x + r.a[1] * y;
          return r.sense === "<=" ? v <= r.rhs + 1e-9 : r.sense === ">=" ? v >= r.rhs - 1e-9 : Math.abs(v - r.rhs) < 1e-9;
        });
        for (let x = 0; x <= M2; x++) for (let y = 0; y <= M2; y++) {
          if (!ok(problem.cons, x, y)) continue;
          const inNode = ok(rows, x, y);
          g += '<circle class="pt ' + (inNode ? "in" : "out") + '" cx="' + sx(x) + '" cy="' + sy(y) + '" r="' + (inNode ? 3.4 : 2.4) + '"/>';
        }
      }

      if (node.lp) {
        const z = node.lp.z, c1 = problem.c[0], c2 = problem.c[1];
        let x1, y1, x2, y2;
        if (Math.abs(c2) > 1e-12) { x1 = 0; y1 = (z - c1 * 0) / c2; x2 = M2; y2 = (z - c1 * M2) / c2; }
        else { x1 = x2 = z / c1; y1 = 0; y2 = M2; }
        g += '<line class="objline" clip-path="url(#plotClip)" x1="' + sx(x1) + '" y1="' + sy(y1) + '" x2="' + sx(x2) + '" y2="' + sy(y2) + '"/>';
        g += '<circle class="lpdot" cx="' + sx(node.lp.x[0]) + '" cy="' + sy(node.lp.x[1]) + '" r="6.5"/>';
      }
      if (state.incumbent) {
        g += '<text class="star" x="' + sx(state.incumbent.x[0]) + '" y="' + (sy(state.incumbent.x[1]) + 6) + '" text-anchor="middle">\u2605</text>';
      }
      g += '<text class="axis" x="' + sx(M2) + '" y="' + (sy(0) + 32) + '" text-anchor="end">' + varName(0) + "</text>";
      g += '<text class="axis" x="' + (sx(0) - 26) + '" y="' + (sy(M2) - 6) + '">' + varName(1) + "</text>";

      $("plot").innerHTML = '<defs><clipPath id="plotClip"><rect x="' + sx(0) + '" y="' + sy(M2) + '" width="' + (sx(M2) - sx(0)) + '" height="' + (sy(0) - sy(M2)) + '"/></clipPath></defs>' + g;
    }

    /* ---------- log and results ---------- */

    function renderLog() {
      const el = $("log");
      if (!state.log.length) {
        el.innerHTML = '<li class="muted">Nothing has run yet. Press Step.</li>';
        return;
      }
      el.innerHTML = state.log.map(t => "<li>" + esc(t) + "</li>").join("");
      el.scrollTop = el.scrollHeight;
    }

    function renderResults() {
      const el = $("results");
      if (!state.done) {
        el.innerHTML = '<p class="muted">The search is still running. Press Run to the end to see the final result, or keep stepping.</p>';
        return;
      }
      let html = "";
      if (state.error) html += '<p class="error">' + esc(state.error) + "</p>";
      if (state.incumbent) {
        const inc = state.incumbent;
        html += '<div class="final"><h3>Optimal integer solution</h3><table class="kv"><tbody>' +
          inc.x.map((v, j) => "<tr><th>" + varName(j) + "</th><td>" + v + "</td></tr>").join("") +
          "<tr><th>Objective value z</th><td>" + esc(decStr(dispObj(problem, inc.z))) + "</td></tr>" +
          "<tr><th>Nodes explored</th><td>" + state.explored + "</td></tr>" +
          "<tr><th>Nodes created</th><td>" + state.nodes.length + "</td></tr>" +
          "<tr><th>Found at</th><td>Node " + inc.nodeId + "</td></tr></tbody></table></div>";
      } else if (!state.error) {
        html += '<div class="final"><h3>No integer feasible solution</h3><p>The search finished after exploring ' + state.explored + " nodes and found no integer solution.</p></div>";
      }
      el.innerHTML = html;
    }

    /* ---------- events ---------- */

    function init() {
      $("problemInput").value = DEFAULT_PROBLEM;
      $("loadBtn").addEventListener("click", load);
      $("stepBtn").addEventListener("click", stepOnce);
      $("backBtn").addEventListener("click", stepBack);
      $("playBtn").addEventListener("click", togglePlay);
      $("endBtn").addEventListener("click", runToEnd);
      $("resetBtn").addEventListener("click", resetRun);
      $("nodeRule").addEventListener("change", resetRun);
      $("branchRule").addEventListener("change", resetRun);
      $("speed").addEventListener("change", () => { if (timer) { stopPlay(); togglePlay(); } });
      $("treeWrap").addEventListener("click", e => {
        const g = e.target.closest("[data-id]");
        if (!g) return;
        state.selected = +g.getAttribute("data-id");
        render(false);
      });
      $("treeWrap").addEventListener("keydown", e => {
        if (e.key !== "Enter" && e.key !== " ") return;
        const g = e.target.closest("[data-id]");
        if (!g) return;
        e.preventDefault();
        state.selected = +g.getAttribute("data-id");
        render(false);
      });
      document.addEventListener("keydown", e => {
        const tag = (e.target.tagName || "").toLowerCase();
        if (tag === "textarea" || tag === "select" || tag === "input") return;
        if (e.key === "ArrowRight") { stepOnce(); e.preventDefault(); }
        if (e.key === "ArrowLeft") { stepBack(); e.preventDefault(); }
      });
      load();
    }

    init();
  })();
}
