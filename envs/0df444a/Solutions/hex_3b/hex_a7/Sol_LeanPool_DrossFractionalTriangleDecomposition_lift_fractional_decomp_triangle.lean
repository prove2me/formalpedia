-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.lift_fractional_decomp_triangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:33:38.00136+00:00
-- url     : https://prove2.me/submissions/d55b3067-a769-4a79-970a-8f3b4cec7cec

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
public import Theorems.hex_f1.hex_fe.Thm_LeanPool_DrossFractionalTriangleDecomposition_sum_truncated_cliques
public import Theorems.hex_17.hex_d1.Thm_LeanPool_DrossFractionalTriangleDecomposition_deleted_edge_not_in_clique
public import Theorems.hex_78.hex_fd.Thm_LeanPool_DrossFractionalTriangleDecomposition_triangle_indicator_sum
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hdec : FractionalTriangleDecomp (G.deleteEdges (triEdges {u, v, w}))) :
    FractionalTriangleDecomp G := by
  classical
  let T : Finset V := {u, v, w}
  let G' := G.deleteEdges (triEdges T)
  rcases hdec with ⟨a, ha, hcov⟩
  refine ⟨fun t => (if t ∈ G'.cliqueFinset 3 then a t else 0) +
      (if t = T then 1 else 0), ?_, ?_⟩
  · intro t
    exact add_nonneg (by split <;> simp_all) (by split <;> norm_num)
  · intro e he
    have hsplit :
        (∑ t ∈ G.cliqueFinset 3,
          if e ∈ triEdges t then
            ((if t ∈ G'.cliqueFinset 3 then a t else 0) + (if t = T then 1 else 0)) else 0) =
        (∑ t ∈ G.cliqueFinset 3,
          if e ∈ triEdges t then (if t ∈ G'.cliqueFinset 3 then a t else 0) else 0) +
        (∑ t ∈ G.cliqueFinset 3,
          if e ∈ triEdges t then (if t = T then 1 else 0) else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t ht
      by_cases het : e ∈ triEdges t <;> simp [het]
    rw [hsplit, sum_truncated_cliques G (triEdges T) 3 a e,
      triangle_indicator_sum G huv huw hvw e]
    by_cases heT : e ∈ triEdges T
    · have hz : (∑ t ∈ G'.cliqueFinset 3, if e ∈ triEdges t then a t else 0) = 0 := by
        apply sum_eq_zero
        intro t ht
        simp [deleted_edge_not_in_clique G (triEdges T) heT ht]
      change (∑ t ∈ G'.cliqueFinset 3, if e ∈ triEdges t then a t else 0) +
        (if e ∈ triEdges T then 1 else 0) = 1
      simp [hz, heT]
    · have heG' : e ∈ G'.edgeFinset := by
        rw [edgeFinset_deleteEdges]
        exact mem_sdiff.mpr ⟨he, heT⟩
      simpa [G', T, heT] using hcov e heG'
end LeanPool.DrossFractionalTriangleDecomposition
