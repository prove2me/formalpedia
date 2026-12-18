-- Prove2me | Definitions.hex_99.hex_d6.Def_P06_GTreeBalancedSeparatorModel
-- name    : P06_GTreeBalancedSeparatorModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T10:53:41.722227+00:00
-- url     : https://prove2.me/theorems/99d6f7bd-99ee-5e37-8117-7b393ed00aad
-- title:
--   Finite tree decompositions of finite graphs
-- statement:
--   A finite tree decomposition of a finite simple graph with vertex coverage, edge coverage, running intersection, and a stated uniform bag-size bound.
-- source:
--   Standalone formalization of the actual-graph tree-decomposition separator step associated with P06. It is not a proof of the P06 encoding-to-treewidth lower bound.

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

namespace TreewidthEncoding

/-- A finite tree decomposition of a finite simple graph, with vertex and edge coverage,
    running intersection, and a uniform bag-size bound. -/
structure FiniteTreeDecomposition {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (T : Type*) [Fintype T] [DecidableEq T] where
  tree : SimpleGraph T
  isTree : tree.IsTree
  bags : T → Finset V
  width : ℕ
  bag_bound : ∀ t, (bags t).card ≤ width + 1
  coversVertices : ∀ v, ∃ t, v ∈ bags t
  coversEdges : ∀ ⦃x y⦄, G.Adj x y → ∃ t, x ∈ bags t ∧ y ∈ bags t
  runningIntersection : ∀ v a b, v ∈ bags a → v ∈ bags b →
    Relation.ReflTransGen
      (fun p q => tree.Adj p q ∧ v ∈ bags p ∧ v ∈ bags q) a b

end TreewidthEncoding


