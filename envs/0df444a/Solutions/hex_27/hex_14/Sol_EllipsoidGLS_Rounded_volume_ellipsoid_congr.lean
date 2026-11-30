-- Prove2me | solution 1 for EllipsoidGLS.Rounded.volume_ellipsoid_congr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:24.450386+00:00
-- url     : https://prove2.me/submissions/27a5085b-2e0e-4c76-a2cd-1fc2d6d5813c

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run

open Matrix

theorem vol_congr_quad {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (u : Fin n → ℝ) :
    (M *ᵥ u) ⬝ᵥ (M * A * Mᵀ)⁻¹ *ᵥ (M *ᵥ u) = u ⬝ᵥ A⁻¹ *ᵥ u := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have h1 : M⁻¹ *ᵥ (M *ᵥ u) = u := by rw [mulVec_mulVec, hMM, one_mulVec]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec,
    ← mulVec_mulVec, h1, dotProduct_mulVec, vecMul_transpose, h1]

theorem solution {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (hM : M.det ≠ 0) (z z' : Fin n → ℝ) :
    MeasureTheory.volume (LinearOptimization.ellipsoid z' (M * A * Mᵀ)) =
      ENNReal.ofReal |M.det| * MeasureTheory.volume (LinearOptimization.ellipsoid z A) := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMM' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hset : LinearOptimization.ellipsoid z' (M * A * Mᵀ) =
      (fun w => w + z') '' (Matrix.toLin' M ''
        ((fun y => y + -z) '' LinearOptimization.ellipsoid z A)) := by
    ext x
    simp only [Set.mem_image, LinearOptimization.ellipsoid, Set.mem_ofPred_eq,
      Matrix.toLin'_apply]
    constructor
    · intro hx
      refine ⟨M *ᵥ (M⁻¹ *ᵥ (x - z')), ⟨M⁻¹ *ᵥ (x - z'), ⟨M⁻¹ *ᵥ (x - z') + z, ?_, ?_⟩, rfl⟩, ?_⟩
      · rw [add_sub_cancel_right, ← vol_congr_quad A M hM, mulVec_mulVec, hMM', one_mulVec]
        exact hx
      · simp
      · rw [mulVec_mulVec, hMM', one_mulVec]; abel
    · rintro ⟨w, ⟨u, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      have := vol_congr_quad A M hM (y + -z)
      simp only [add_sub_cancel_right]
      rw [this]; simpa [sub_eq_add_neg] using hy
  rw [hset, Set.image_add_right, MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    Set.image_add_right, MeasureTheory.measure_preimage_add_right]
