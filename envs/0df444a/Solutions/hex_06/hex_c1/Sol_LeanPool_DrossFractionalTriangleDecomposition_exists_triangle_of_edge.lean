-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.exists_triangle_of_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:29:36.516185+00:00
-- url     : https://prove2.me/submissions/8a92511e-ecc2-4a48-abf3-a590f1dfe5e8

module
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
public import Mathlib.Tactic.Positivity
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) (hm : G.edgeFinset.Nonempty) :
    0 < (G.cliqueFinset 3).card := by
  rw [Finset.card_pos]
  obtain ⟨e, he⟩ := hm
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.inductionOn with
  | hf u v =>
    have huv : G.Adj u v := he
    have hcardV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    have hdu : 9 * Fintype.card V ≤ 10 * G.degree u :=
      le_trans h (by simpa using Nat.mul_le_mul_left 10 (G.minDegree_le_degree u))
    have hdv : 9 * Fintype.card V ≤ 10 * G.degree v :=
      le_trans h (by simpa using Nat.mul_le_mul_left 10 (G.minDegree_le_degree v))
    have hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty := by
      rw [← Finset.card_pos]
      have hun : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V :=
        le_trans (Finset.card_le_univ _) (le_of_eq Finset.card_univ)
      have hsum := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
      rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hsum
      omega
    obtain ⟨w, hw⟩ := hinter
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
    exact ⟨{u, v, w}, SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_iff.mpr ⟨u, v, w, huv, hw.1, hw.2, rfl⟩)⟩
end LeanPool.DrossFractionalTriangleDecomposition
