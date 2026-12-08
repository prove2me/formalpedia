-- Prove2me | Definitions.hex_38.hex_62.Def_AHU_PathProblems_SpanningTree
-- name    : AHU_PathProblems_SpanningTree
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:45.17672+00:00
-- url     : https://prove2.me/theorems/3862ee90-4b28-5b10-956b-bb361c38a3e1
-- title:
--   Spanning trees of an undirected graph and their cost
-- statement:
--   An undirected graph $G=(V,E)$ is a simple graph on $V$. A **spanning tree** for $G$ is a tree $S=(V,T)$ on all of $V$ with $T\subseteq E$, i.e. a subgraph $H\le G$ that is a tree. A cost function $c$ maps edges (unordered pairs) to real numbers. The **cost** of $H$ is $\sum_{e\in T}c(e)$. A **minimum-cost spanning tree** is a spanning tree whose cost is at most that of every spanning tree for $G$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §5.1, p. 172 (spanning trees and their cost)

import Mathlib

namespace AHU.PathProblems

/-!
# Spanning trees and their costs (AHU 1974, §5.1, p. 172)

An undirected graph `G = (V, E)` is a `SimpleGraph V`; its edges are unordered pairs `Sym2 V`.
A spanning tree `S = (V, T)` for `G` is an undirected tree on all of `V` whose edges are edges of
`G`: a subgraph `H ≤ G` (on the full vertex set) with `H.IsTree`. The cost function `c` maps
edges to real numbers (p. 172); the cost of a spanning tree is the sum of the costs of its edges.
-/

/-- `H` is a spanning tree for `G`: a tree on all of `V` all of whose edges are edges of `G`. -/
def IsSpanningTree {V : Type*} (G H : SimpleGraph V) : Prop :=
  H ≤ G ∧ H.IsTree

/-- The cost of the graph `H` (a spanning tree, in use) under `c`: the sum of the costs of its
edges. -/
noncomputable def edgeCost {V : Type*} [Fintype V] (c : Sym2 V → ℝ) (H : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (· ∈ H.edgeSet), c e

/-- `H` is a minimum-cost spanning tree for `G` under `c`. -/
def IsMinCostSpanningTree {V : Type*} [Fintype V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    (H : SimpleGraph V) : Prop :=
  IsSpanningTree G H ∧ ∀ H' : SimpleGraph V, IsSpanningTree G H' → edgeCost c H ≤ edgeCost c H'

end AHU.PathProblems


