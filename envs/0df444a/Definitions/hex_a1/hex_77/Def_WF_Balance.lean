-- Prove2me | Definitions.hex_a1.hex_77.Def_WF_Balance
-- name    : WF_Balance
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:06:48.525252+00:00
-- url     : https://prove2.me/theorems/a177ba5e-3045-5590-97d5-db9f0c76dee1
-- title:
--   Definitions from Balance: SignedDigraph, IsBalanced, SignsAgree, toSignedGraph, SignedGraph, IsBalanced, IsClusterable, IsClusterableFin, IsClustering, IsPositive, negCount, sgn
-- statement:
--   Definitions used in the formal proof of Theorems from Wasserman and Faust, Social Network Analysis: `SignedDigraph`, `IsBalanced`, `SignsAgree`, `toSignedGraph`, `SignedGraph`, `IsBalanced`, `IsClusterable`, `IsClusterableFin`, `IsClustering`, `IsPositive`, `negCount`, `sgn`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/WassermanFaust/WassermanFaust/Balance.lean

import Mathlib

open SimpleGraph

namespace WassermanFaust

/-- A signed graph: a simple graph whose lines are labelled positive or negative. -/
structure SignedGraph (V : Type*) where
  /-- The underlying (undirected) graph. -/
  graph : SimpleGraph V
  /-- `negative e` is `true` when the line `e` is negative. Only lines of `graph` matter. -/
  negative : Sym2 V → Bool

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

/-- The number of negative lines on a walk, counted with multiplicity. -/
def negCount {u v : V} (p : S.graph.Walk u v) : ℕ := p.edges.countP S.negative

/-- A closed walk is positive when it has an even number of negative lines. -/
def IsPositive {u : V} (c : S.graph.Walk u u) : Prop := Even (S.negCount c)

/-- **Balance** (Cartwright and Harary): every cycle of the signed graph is positive. -/
def IsBalanced : Prop := ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.IsPositive c

/-- **Clusterability** (Davis): there is a partition of the nodes into clusters (the classes of
a setoid) such that each positive line joins two nodes of the same cluster and each negative line
joins nodes of different clusters. -/
def IsClusterable : Prop :=
  ∃ r : Setoid V, ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ ¬ r u v)

variable {S}

/-- The sign of a single line as an element of `ZMod 2` (`1` for negative). -/
def sgn (e : Sym2 V) : ZMod 2 := if S.negative e then 1 else 0

/-- A setoid whose classes are the clusters of a clustering. -/
def IsClustering (r : Setoid V) : Prop :=
  ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ ¬ r u v)

/-- **Definition 6.3** in the book's form: the nodes can be partitioned into a finite number of
subsets (labelled by `Fin n`) such that each positive line joins two nodes in the same subset and
each negative line joins two nodes in different subsets. For a finite node set this is
`IsClusterable`. -/
def IsClusterableFin : Prop :=
  ∃ (n : ℕ) (c : V → Fin n), ∀ u v, S.graph.Adj u v → (S.negative s(u, v) = true ↔ c u ≠ c v)

end SignedGraph

/-- A signed digraph: a directed graph whose arcs are labelled positive or negative. -/
structure SignedDigraph (V : Type*) where
  /-- `arc u v` holds when there is an arc from `u` to `v` (loops are ignored). -/
  arc : V → V → Prop
  /-- `negative u v` is `true` when the arc from `u` to `v` is negative. -/
  negative : V → V → Bool

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

open Classical in
/-- The signed graph of semipaths: two distinct nodes are joined when an arc goes between them in
either direction, and the line is negative when such an arc is negative. When reciprocated arcs
carry the same sign (`SignsAgree`), each line has the sign of the arcs it comes from. -/
noncomputable def toSignedGraph : SignedGraph V where
  graph :=
    { Adj := fun u v => u ≠ v ∧ (D.arc u v ∨ D.arc v u)
      symm := ⟨fun _ _ ⟨h, h'⟩ => ⟨h.symm, h'.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  negative := Sym2.lift ⟨fun u v => (decide (D.arc u v) && D.negative u v) ||
    (decide (D.arc v u) && D.negative v u), fun _ _ => Bool.or_comm _ _⟩

/-- Reciprocated arcs `u → v` and `v → u` carry the same sign. -/
def SignsAgree : Prop := ∀ u v, D.arc u v → D.arc v u → D.negative u v = D.negative v u

/-- **Definition 6.2** (Wasserman–Faust). A signed digraph is balanced if and only if all its
semicycles have positive signs. A semicycle ignores the directions of the arcs: it is a cycle of
`toSignedGraph`, and its sign is the product of the signs of its arcs. -/
def IsBalanced : Prop := D.toSignedGraph.IsBalanced

variable {D}

end SignedDigraph

end WassermanFaust


