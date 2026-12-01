-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triThrough_bounds_delta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:27:38.736351+00:00
-- url     : https://prove2.me/submissions/a67c2909-cd66-42f4-a528-8e486c2d43f0

module
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
public import Theorems.hex_70.hex_d1.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_edge


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ)
    (hδ_deg : (Fintype.card V : ℝ) - G.minDegree ≤ δ * Fintype.card V)
    {u v : V} (huv : G.Adj u v) :
    (1 - 2 * δ) * (Fintype.card V : ℝ) ≤ (triThrough G (s(u, v)) : ℝ)
      ∧ (triThrough G (s(u, v)) : ℝ) ≤ (Fintype.card V : ℝ) := by
  rw [triThrough_edge G huv]
  refine ⟨?_, ?_⟩
  · have hie : G.degree u + G.degree v ≤ Fintype.card V + codeg G u v := by
      rw [codeg]
      have hun : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V :=
        le_trans (Finset.card_le_univ _) (le_of_eq Finset.card_univ)
      have hsum := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
      rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hsum
      omega
    have hdu : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
    have hdv : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    have hier : (G.degree u : ℝ) + G.degree v ≤ Fintype.card V + codeg G u v := by
      exact_mod_cast hie
    have hdur : (G.minDegree : ℝ) ≤ G.degree u := by exact_mod_cast hdu
    have hdvr : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast hdv
    nlinarith [hier, hdur, hdvr, hδ_deg]
  · have hc : codeg G u v ≤ Fintype.card V := by
      rw [codeg]; exact le_trans (Finset.card_le_univ _) (le_of_eq Finset.card_univ)
    exact_mod_cast hc
end LeanPool.DrossFractionalTriangleDecomposition
