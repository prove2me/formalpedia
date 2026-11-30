-- Prove2me | Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
-- name    : GirthFiltering_RandomFiltering_ListGraph
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:01:12.297478+00:00
-- url     : https://prove2.me/theorems/22c6d136-1480-56dc-9c11-156a2980ab58
-- title:
--   List multigraphs of edge records: cycles, thresholds, walks, cost additivity
-- statement:
--   Combinatorial vocabulary for the edge-record lists manipulated by the threshold program (Algorithm 2) of Yablon's girth paper.
--
--   A list $L=(e_0,\dots,e_{m-1})$ of active edge records is read as an undirected multigraph: each position $i$ is an edge joining the natural-number vertex IDs $u(e_i)$ and $v(e_i)$, and carries a weight $\ell(e_i)$ and a real label $X(e_i)$. Loops and parallel records are allowed.
--
--   1. A **list cycle** is a cyclic sequence of $k\ge 1$ pairwise distinct positions $i_0,\dots,i_{k-1}$ and pairwise distinct vertices $w_0,\dots,w_{k-1}$ such that $e_{i_j}$ joins $w_j$ and $w_{j+1 \bmod k}$. The list is **cyclic** if it has a list cycle.
--   2. The **list threshold** is the largest cycle bottleneck
--   $$\tau(L)=\sup_{C}\ \min_{j}X(e_{i_j})\in\overline{\mathbb R},$$
--   with value $-\infty$ when $L$ is a forest.
--   3. A **walk** is a sequence of oriented positions whose consecutive endpoints match; $\operatorname{src}$ and $\operatorname{dst}$ give the endpoints of a record traversed in a given direction.
--   4. The **vertex set** of $L$ is the set of IDs incident to some record, one-step **adjacency** relates the two endpoints of a record, and **relabelling** by $\varphi:\mathbb N\to\mathbb N$ renames both endpoints (this is how component contraction acts).
--   5. A charged program is **cost-additive** if, started from any counter value $n$, it returns the same value and ends at $n$ plus its own cost; all programs of the mission have this property because none reads its counter.
--
--   These notions let the correctness and linear cost of the selection, component analysis, contraction and threshold routines be stated as reusable lemmas about lists, independently of the input graph.
--
--   **Formalization Note** Cycles are indexed by `Fin length`, exactly as the graph-level `Cycle` structure of the mission, with positions of type `Fin L.length`.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 2, Algorithm 2 (p. 5) and the median-recursion description (p. 4)

import Definitions.hex_c3.hex_57.Def_GirthFiltering_RandomFiltering_Estimator
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

/-- A charged program is cost-additive when it never reads its counter: started
from any counter value `n`, it returns the same value and adds its own cost. -/
def CostAdditive {α : Type} (p : Charged α) : Prop :=
  ∀ n : ℕ, p.run n = ((runCharged p).1, n + (runCharged p).2)

/-- The record `e` joins `a` and `b`, in either orientation. -/
def ActiveEdge.Joins (e : ActiveEdge) (a b : ℕ) : Prop :=
  (e.u = a ∧ e.v = b) ∨ (e.v = a ∧ e.u = b)

/-- Start of the record `e` traversed in direction `d` (`true` means `u → v`). -/
def ActiveEdge.src (e : ActiveEdge) (d : Bool) : ℕ := if d then e.u else e.v

/-- End of the record `e` traversed in direction `d` (`true` means `u → v`). -/
def ActiveEdge.dst (e : ActiveEdge) (d : Bool) : ℕ := if d then e.v else e.u

/-- A simple cycle in the multigraph whose edges are the positions of the list `L`
and whose vertices are natural-number IDs. Loops and parallel records give cycles
of lengths one and two. -/
structure ListCycle (L : List ActiveEdge) where
  length : ℕ
  positive : 0 < length
  vertex : Fin length → ℕ
  edge : Fin length → Fin L.length
  vertices_distinct : Function.Injective vertex
  edges_distinct : Function.Injective edge
  incident : ∀ i : Fin length,
    (L.get (edge i)).Joins (vertex i)
      (vertex ⟨(i.val + 1) % length, Nat.mod_lt _ positive⟩)

/-- The list multigraph contains a cycle. -/
def ListCyclic (L : List ActiveEdge) : Prop := Nonempty (ListCycle L)

/-- The records of a cycle, in cyclic order. -/
def cycleEdges {L : List ActiveEdge} (C : ListCycle L) : List ActiveEdge :=
  List.ofFn (fun i : Fin C.length => L.get (C.edge i))

/-- Total weight of a list of records. -/
def listWeight (L : List ActiveEdge) : ℝ := (L.map ActiveEdge.weight).sum

/-- Largest cycle bottleneck of the labels stored in the records; `⊥` for a forest. -/
noncomputable def listThreshold (L : List ActiveEdge) : EReal :=
  ⨆ C : ListCycle L, ⨅ i : Fin C.length, ((L.get (C.edge i)).label : EReal)

/-- One-edge adjacency in the list multigraph. -/
def listAdj (L : List ActiveEdge) (a b : ℕ) : Prop := ∃ e ∈ L, e.Joins a b

/-- The vertex IDs incident to some record of the list. -/
def listVertices (L : List ActiveEdge) : Finset ℕ :=
  (L.map ActiveEdge.u ++ L.map ActiveEdge.v).toFinset

/-- Rename both endpoints of a record (used for contraction). -/
def relabel (φ : ℕ → ℕ) (e : ActiveEdge) : ActiveEdge :=
  { e with u := φ e.u, v := φ e.v }

/-- A walk in the list multigraph, as a list of oriented record positions. -/
def IsListWalk (L : List ActiveEdge) : ℕ → List (Fin L.length × Bool) → ℕ → Prop
  | a, [], b => a = b
  | a, t :: ts, b => (L.get t.1).src t.2 = a ∧ IsListWalk L ((L.get t.1).dst t.2) ts b

end GirthFiltering.RandomFiltering


