-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.degree_le_card_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:30:19.870769+00:00
-- url     : https://prove2.me/submissions/a82f2cb4-908c-4799-aea6-307cd2c32631

module
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u ≤ Fintype.card V - 1 := by
  classical
  rw [SimpleGraph.degree]
  calc
    (G.neighborFinset u).card ≤ (Finset.univ \ {u}).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h
      rw [h] at hv
      simp only [SimpleGraph.mem_neighborFinset] at hv
      exact G.loopless.irrefl u hv
    _ = Fintype.card V - 1 := by rw [card_sdiff]; simp
end LeanPool.DrossFractionalTriangleDecomposition
