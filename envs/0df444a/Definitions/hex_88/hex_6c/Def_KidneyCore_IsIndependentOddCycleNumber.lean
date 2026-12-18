-- Prove2me | Definitions.hex_88.hex_6c.Def_KidneyCore_IsIndependentOddCycleNumber
-- name    : KidneyCore_IsIndependentOddCycleNumber
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:30:09.01352+00:00
-- url     : https://prove2.me/theorems/886c8460-4d91-56ea-8165-9a5a18ccebc3
-- title:
--   Mutual compatibility, independent odd cycles, and $\nu(G)$
-- statement:
--   Pairwise exchange uses the undirected mutual-compatibility relation. An odd cycle family is independent when its cycles are vertex-disjoint and no mutual edge joins vertices in different cycles. `IsIndependentOddCycleNumber G ν` requires both a family of size $\nu$ and an upper bound on every such family, avoiding an empty-maximum convention. Bipartiteness is a two-coloring of this mutual graph.
-- source:
--   arXiv:2602.10725v2, Definition 5

import Definitions.hex_ed.hex_12.Def_KidneyCore_CompatibilityGraph

namespace KidneyCore

/-- Mutual compatibility, the undirected graph used for pairwise exchange. -/
def MutuallyCompatible {V : Type*} (G : CompatibilityGraph V) (u v : V) : Prop :=
  G.edge u v ∧ G.edge v u

/-- A vertex-simple odd cycle in the mutual-compatibility graph. -/
structure MutualOddCycle {V : Type*} (G : CompatibilityGraph V) where
  length : ℕ
  length_ge_three : 3 ≤ length
  odd_length : Odd length
  vertex : Fin length → V
  vertex_injective : Function.Injective vertex
  compatible : ∀ i, MutuallyCompatible G (vertex i) (vertex (cyclicSucc (by omega) i))

/-- An independent family of odd cycles: globally vertex-disjoint, with no mutual edge joining
different cycles. -/
structure IndependentOddCycleFamily {V : Type*} (G : CompatibilityGraph V) where
  count : ℕ
  cycle : Fin count → MutualOddCycle G
  globally_disjoint :
    ∀ a b i j, a ≠ b → (cycle a).vertex i ≠ (cycle b).vertex j
  no_cross_edge :
    ∀ a b i j, a ≠ b →
      ¬ MutuallyCompatible G ((cycle a).vertex i) ((cycle b).vertex j)

/-- `ν` is the maximum cardinality of an independent family of odd cycles. The existence clause
prevents an empty or unbounded maximum convention from carrying the statement. -/
def IsIndependentOddCycleNumber {V : Type*} (G : CompatibilityGraph V) (ν : ℕ) : Prop :=
  (∃ F : IndependentOddCycleFamily G, F.count = ν) ∧
  ∀ F : IndependentOddCycleFamily G, F.count ≤ ν

/-- Bipartiteness of the mutual-compatibility graph. -/
def MutualGraphBipartite {V : Type*} (G : CompatibilityGraph V) : Prop :=
  ∃ color : V → Bool, ∀ u v, MutuallyCompatible G u v → color u ≠ color v

end KidneyCore


