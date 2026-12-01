-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.adj_of_minDegree_eq_card_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:30:55.03984+00:00
-- url     : https://prove2.me/submissions/98325935-351a-44e7-8b30-28986056dd2b

module
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
public import Theorems.hex_1b.hex_cd.Thm_LeanPool_DrossFractionalTriangleDecomposition_degree_le_card_sub_one
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : G.minDegree = Fintype.card V - 1) {u v : V} (huv : u ≠ v) :
    G.Adj u v := by
  classical
  have hdeg_u : G.degree u = Fintype.card V - 1 :=
    Nat.le_antisymm (degree_le_card_sub_one G u) (hmin ▸ G.minDegree_le_degree u)
  have hsub : G.neighborFinset u ⊆ Finset.univ \ {u} := by
    intro w hw
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h
    rw [h] at hw
    simp only [SimpleGraph.mem_neighborFinset] at hw
    exact G.loopless.irrefl u hw
  have hcard : (G.neighborFinset u).card = (Finset.univ \ {u}).card := by
    rw [SimpleGraph.degree] at hdeg_u
    rw [hdeg_u, card_sdiff]; simp
  have hneigh : G.neighborFinset u = Finset.univ \ {u} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  have hv : v ∈ G.neighborFinset u := by
    rw [hneigh]
    simp [Ne.symm huv]
  exact (G.mem_neighborFinset u v).mp hv
end LeanPool.DrossFractionalTriangleDecomposition
