-- Prove2me | solution 1 for LiCriterion.one_lt_modulus_iff_re_lt_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:09:03.793898+00:00
-- url     : https://prove2.me/submissions/700ed90d-51f7-4ee5-80b7-bd89d77b2c06

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Theorems.hex_22.hex_c0.Thm_LiCriterion_norm_sq_ineq_to_re
import Theorems.hex_67.hex_3e.Thm_LiCriterion_norm_sq_lt_norm_sq

set_option autoImplicit false
open LiCriterion
open Complex Real
namespace LiCriterion
theorem _root_.solution (ρ : ℂ) (hρ : ρ ≠ 0) : 1 < ‖1 - 1 / ρ‖ ↔ ρ.re < 1 / 2 := by
  have h1 : (1 : ℂ) - (1 : ℂ) / ρ = (ρ - 1) / ρ := by
    field_simp
  rw [h1, norm_div]
  have hρnorm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hρnorm_ne : ‖ρ‖ ≠ 0 := ne_of_gt hρnorm_pos
  have hdiv : (1 : ℝ) < ‖ρ - 1‖ / ‖ρ‖ ↔ ‖ρ‖ < ‖ρ - 1‖ := by
    constructor
    · intro hlt
      have hmul : (1 : ℝ) * ‖ρ‖ < (‖ρ - 1‖ / ‖ρ‖) * ‖ρ‖ :=
        mul_lt_mul_of_pos_right hlt hρnorm_pos
      simpa [div_eq_mul_inv, mul_assoc, hρnorm_ne] using hmul
    · intro hlt
      have hdiv' : ‖ρ‖ / ‖ρ‖ < ‖ρ - 1‖ / ‖ρ‖ :=
        div_lt_div_of_pos_right hlt hρnorm_pos
      simpa [hρnorm_ne] using hdiv'
  have hsq : ‖ρ‖ < ‖ρ - 1‖ ↔ ‖ρ‖ ^ 2 < ‖ρ - 1‖ ^ 2 := by
    have hnn1 : 0 ≤ ‖ρ‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖ρ - 1‖ := norm_nonneg _
    exact norm_sq_lt_norm_sq (a := ‖ρ‖) (b := ‖ρ - 1‖) hnn1 hnn2
  have hre : ‖ρ‖ ^ 2 < ‖ρ - 1‖ ^ 2 ↔ ρ.re < 1 / 2 := by
    have h := (norm_sq_ineq_to_re (ρ := (1 - ρ)))
    have h' : ‖ρ‖ ^ 2 < ‖1 - ρ‖ ^ 2 ↔ (1 - ρ).re > 1 / 2 := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
    have h'' : ‖ρ‖ ^ 2 < ‖ρ - 1‖ ^ 2 ↔ (1 - ρ).re > 1 / 2 := by
      simpa [norm_sub_rev] using h'
    constructor
    · intro hlt
      have : (1 - ρ).re > 1 / 2 := (h'').1 hlt
      have : (1 : ℝ) - ρ.re > 1 / 2 := by simpa [sub_re, one_re] using this
      linarith
    · intro hlt
      have : (1 : ℝ) - ρ.re > 1 / 2 := by linarith
      have : (1 - ρ).re > 1 / 2 := by simpa [sub_re, one_re] using this
      exact (h'').2 this
  constructor
  · intro hlt
    have hlt' : ‖ρ‖ < ‖ρ - 1‖ := (hdiv).1 hlt
    have hsq' : ‖ρ‖ ^ 2 < ‖ρ - 1‖ ^ 2 := (hsq).1 hlt'
    exact (hre).1 hsq'
  · intro hlt
    have hsq' : ‖ρ‖ ^ 2 < ‖ρ - 1‖ ^ 2 := (hre).2 hlt
    have hlt' : ‖ρ‖ < ‖ρ - 1‖ := (hsq).2 hsq'
    exact (hdiv).2 hlt'
end LiCriterion
