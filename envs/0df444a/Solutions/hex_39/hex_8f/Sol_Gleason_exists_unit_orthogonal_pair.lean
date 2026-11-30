-- Prove2me | solution 1 for Gleason.exists_unit_orthogonal_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:58:37.405096+00:00
-- url     : https://prove2.me/submissions/30915065-3e7d-4ee7-a250-d16c7937b07b

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (s t : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ ⟪s, w⟫_ℝ = 0 ∧ ⟪t, w⟫_ℝ = 0 := by
  classical
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ (({s, t} : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) with hK
  have hKle : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card ({s, t} : Finset _)).trans Finset.card_le_two
  have hKo : Kᗮ ≠ ⊥ := by
    intro h
    have := Submodule.finrank_add_finrank_orthogonal K
    rw [h, finrank_bot, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨w₀, hw₀K, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  have hn : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  refine ⟨(‖w₀‖⁻¹ : ℝ) • w₀, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  · rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
      (by simp)) hw₀K, mul_zero]
  · rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
      (by simp)) hw₀K, mul_zero]
end Gleason
