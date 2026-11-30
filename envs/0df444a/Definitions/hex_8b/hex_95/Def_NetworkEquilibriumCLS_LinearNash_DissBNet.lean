-- Prove2me | Definitions.hex_8b.hex_95.Def_NetworkEquilibriumCLS_LinearNash_DissBNet
-- name    : NetworkEquilibriumCLS_LinearNash_DissBNet
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:39:20.815361+00:00
-- url     : https://prove2.me/theorems/8b952d41-7ad7-4724-9480-54ce6806c21a
-- title:
--   Weighted graphs with NOR bias gadgets (Tscheuschner's $G_f$ construction)
-- statement:
--   This file sets up **biased networks**, the framework behind Tscheuschner's Constituting Theorem 3.3.1(ii): a weighted *core* graph plus gadgets $G_f$ that *look at* some core vertices and *bias* others according to a Boolean function $f$ of what they see.
--
--   A biased network $H$ (`BNet`) has:
--
--   1. core vertices $0,\dots,V-1$, where vertex $0$ is the constant node $T$ and vertex $1$ is the constant node $F$;
--   2. a list of weighted core edges $(u,v,w)$;
--   3. a list of gadgets.
--
--   A gadget (`Gadget`) consists of input vertices $v_0,\dots,v_{k-1}$, a straight-line program of NOR gates, a list of outputs $(r,v)$ and a scale $s$. In the program, wire $j<k$ is input $v_j$ and wire $k+j$ is gate $j$. Each output $(r,v)$ biases the core vertex $v$ with weight $s$ by the value of wire $r$.
--
--   Colours are read relative to $T$. A vertex $u$ is *black* under colouring $c$ when $c(u)=c(0)$, and gadgets compute NOR on blackness (`Gadget.wires`).
--
--   **Compilation.** `BNet.compileW` turns $H$ into an ordinary Max-Cut instance with $V+\sum_g K_g$ vertices, where $K_g$ is the number of gates of $g$. Gate $j$ of gadget $g$ becomes a new vertex joined to its two input wires and to $T$, each by an edge of weight
--   $$W_j=(|\mathrm{outs}_g|+1)\,s_g\,4^{K_g-j}.$$
--   Each output $(r,v)$ becomes an edge of weight $s_g$ between the gate vertex of wire $r$ and $v$. Finally a $T$–$F$ edge of weight $1+\sum(\text{all other weights})$ is added. Parallel edges add up.
--
--   **Robust optimality.** `BNet.RobustOpt H c` says that $c(0)\ne c(1)$ and that every core vertex $v\ge 2$ is happy up to its look weight $\Lambda_v$:
--   $$\sum_{\text{core }u\sim v,\ c(u)=c(v)} w_{uv}+\sum_{\text{biases against }c(v)}s \;\le\; \sum_{\text{core }u\sim v,\ c(u)\ne c(v)} w_{uv}+\sum_{\text{biases for }c(v)}s+\Lambda_v.$$
--   Here the bias of an output $(r,v)$ asks $v$ to take the colour opposite to that of the gate on wire $r$, so a true wire biases $v$ towards $F$'s colour. The quantity $\Lambda_v$ (`lookW`) is the total weight of the gadget edges that read $v$.
--
--   `restrict` reads a colouring of the compiled graph as a colouring of $\mathbb N$, with `false` outside the vertex range.
--
--   This interface separates the gadget compilation (NOR nodes, dissertation Section 3.3) from the problem-specific analysis of Theorem 4.4.2.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), Section 3.3, Constituting Theorem 3.3.1(ii) (printed p.24, PDF p.34) and the NOR-node construction used in the proof of Theorem 4.4.2 (pp.98–106)

import Mathlib

namespace NetworkEquilibriumCLS.LinearNash.Diss

/-- A "looks at / biases" gadget (the graph `G_f` of Tscheuschner's Constituting Theorem 3.3.1(ii)).
Wires are numbered: `0 … inputs.length-1` are the looked-at core vertices `inputs`, and wire
`inputs.length + j` is the `j`-th NOR gate `gates[j] = (a, b)` (reading wires `a, b`, which must be
earlier wires). Each output `(r, v)` attaches the gate on wire `r` to the biased core vertex `v`
by an edge of weight `scale`. -/
structure Gadget where
  inputs : List ℕ
  gates : List (ℕ × ℕ)
  outs : List (ℕ × ℕ)
  scale : ℕ

/-- A core weighted graph on vertices `0 … V-1` (vertex `0` is the constant `T`, vertex `1` the
constant `F`), given by an edge list `(u, v, weight)`, together with bias gadgets. -/
structure BNet where
  V : ℕ
  E : List (ℕ × ℕ × ℕ)
  G : List Gadget

namespace Gadget

/-- Weight of the edges of gate `j` (its two input edges and its edge to `T`). -/
def gw (g : Gadget) (j : ℕ) : ℕ := (g.outs.length + 1) * g.scale * 4 ^ (g.gates.length - j)

/-- Wire values ("blackness") for input values `x`: inputs, then the NOR gates in order. -/
def wires (g : Gadget) (x : List Bool) : List Bool :=
  g.gates.foldl (fun acc p => acc ++ [!(acc.getD p.1 false || acc.getD p.2 false)]) x

/-- The compiled edges of the gadget placed at vertex offset `o`. -/
def edgesAt (g : Gadget) (o : ℕ) : List (ℕ × ℕ × ℕ) :=
  let k := g.inputs.length
  let ref := fun r : ℕ => if r < k then g.inputs.getD r 0 else o + (r - k)
  (g.gates.zipIdx.flatMap fun pj =>
      [(ref pj.1.1, o + pj.2, g.gw pj.2), (ref pj.1.2, o + pj.2, g.gw pj.2), (0, o + pj.2, g.gw pj.2)]) ++
    g.outs.map (fun rv => (o + (rv.1 - k), rv.2, g.scale))

/-- Total weight of the compiled gadget edges. -/
def tot (g : Gadget) : ℕ := ((g.edgesAt 0).map (fun e => e.2.2)).sum

/-- Well-formedness relative to a core of `V` vertices. -/
def WF (g : Gadget) (V : ℕ) : Prop :=
  (∀ u ∈ g.inputs, 1 ≤ u ∧ u < V) ∧
  (∀ j (h : j < g.gates.length), (g.gates[j]).1 < g.inputs.length + j ∧
      (g.gates[j]).2 < g.inputs.length + j) ∧
  (∀ rv ∈ g.outs, g.inputs.length ≤ rv.1 ∧ rv.1 < g.inputs.length + g.gates.length ∧
      2 ≤ rv.2 ∧ rv.2 < V)

end Gadget

namespace BNet

/-- Vertex offset of gadget `i`. -/
def off (H : BNet) (i : ℕ) : ℕ := H.V + ((H.G.take i).map (fun g => g.gates.length)).sum

/-- Number of vertices of the compiled graph. -/
def size (H : BNet) : ℕ := H.V + (H.G.map (fun g => g.gates.length)).sum

/-- All core and gadget edges. -/
def allEdges (H : BNet) : List (ℕ × ℕ × ℕ) :=
  H.E ++ H.G.zipIdx.flatMap (fun gi => gi.1.edgesAt (H.off gi.2))

/-- The weight of the edge `T–F`, heavier than all other edges together. -/
def bigW (H : BNet) : ℕ := 1 + ((H.allEdges).map (fun e => e.2.2)).sum

/-- The compiled Max-Cut weights (upper triangle; parallel edges add up). -/
def compileW (H : BNet) : Fin H.size → Fin H.size → ℕ := fun i j =>
  if i.val < j.val then
    ((((0, 1, H.bigW) :: H.allEdges).filter (fun e =>
        (e.1 == i.val && e.2.1 == j.val) || (e.1 == j.val && e.2.1 == i.val))).map
      (fun e => e.2.2)).sum
  else 0

/-- Well-formedness. -/
def WF (H : BNet) : Prop :=
  2 ≤ H.V ∧ (∀ e ∈ H.E, e.1 < H.V ∧ e.2.1 < H.V ∧ e.1 ≠ e.2.1) ∧ ∀ g ∈ H.G, g.WF H.V

/-- Blackness of a vertex: it has the colour of `T` (vertex `0`). -/
def blk (c : ℕ → Bool) (u : ℕ) : Bool := c u == c 0

/-- Weighted core neighbours `(u, w)` of `v` (one entry per incident core edge). -/
def coreNbr (H : BNet) (v : ℕ) : List (ℕ × ℕ) :=
  H.E.filterMap (fun e => if e.1 = v then some (e.2.1, e.2.2)
    else if e.2.1 = v then some (e.1, e.2.2) else none)

/-- The biases on `v`: for each gadget output `(r, v)`, the target colour (opposite to the colour
of the output gate, which is `T`'s colour iff its wire value is `true`) and the weight. -/
def biasNbr (H : BNet) (c : ℕ → Bool) (v : ℕ) : List (Bool × ℕ) :=
  H.G.flatMap (fun g => (g.outs.filter (fun rv => rv.2 == v)).map (fun rv =>
    (!(if (g.wires (g.inputs.map (blk c))).getD rv.1 false then c 0 else !c 0), g.scale)))

/-- Total weight of the look edges at core vertex `v` (gadget gates reading `v`). -/
def lookW (H : BNet) (v : ℕ) : ℕ :=
  (H.G.flatMap (fun g => g.gates.zipIdx.map (fun pj =>
    (if pj.1.1 < g.inputs.length ∧ g.inputs.getD pj.1.1 0 = v then g.gw pj.2 else 0) +
    (if pj.1.2 < g.inputs.length ∧ g.inputs.getD pj.1.2 0 = v then g.gw pj.2 else 0)))).sum

/-- **Robust biased local optimum** of the core: `T` and `F` differ, and every other core vertex
is happy with respect to its core edges and its ideal biases, up to the total weight of the look
edges at it. -/
def RobustOpt (H : BNet) (c : ℕ → Bool) : Prop :=
  c 0 ≠ c 1 ∧ ∀ v, 2 ≤ v → v < H.V →
    (((H.coreNbr v).filter (fun e => c e.1 == c v)).map (fun e => e.2)).sum +
      (((H.biasNbr c v).filter (fun t => t.1 != c v)).map (fun t => t.2)).sum ≤
    (((H.coreNbr v).filter (fun e => c e.1 != c v)).map (fun e => e.2)).sum +
      (((H.biasNbr c v).filter (fun t => t.1 == c v)).map (fun t => t.2)).sum + H.lookW v

/-- Restriction of a colouring of the compiled graph to `ℕ` (out of range: `false`). -/
def restrict (H : BNet) (b : Fin H.size → Bool) : ℕ → Bool := fun i =>
  if h : i < H.size then b ⟨i, h⟩ else false

end BNet

end NetworkEquilibriumCLS.LinearNash.Diss


