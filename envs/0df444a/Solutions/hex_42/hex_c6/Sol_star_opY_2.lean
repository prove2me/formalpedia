-- Prove2me | solution 2 for star_opY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:48:47.002785+00:00
-- url     : https://prove2.me/submissions/4c91123d-c65c-4de1-bf08-4d2d2724a311

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ef.hex_14.Thm_star_shift
public import Theorems.hex_6a.hex_67.Thm_star_shiftAdj

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal
theorem _root_.solution (k : ℝ) : star (opY k) = -opY k := by
  rw [opY, star_smul]
  have hdiff : star (shiftAdj - shift) = -(shiftAdj - shift) := by
    rw [ContinuousLinearMap.star_eq_adjoint, map_sub,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      star_shiftAdj, star_shift]
    abel
  rw [hdiff]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [smul_neg]
  have hscalar : (starRingEnd ℂ) ((k : ℂ) / 2) = (k : ℂ) / 2 := by
    rw [starRingEnd_apply, star_div₀, star_ofNat]
    simp [Complex.star_def, Complex.conj_ofReal]
  rw [hscalar]
