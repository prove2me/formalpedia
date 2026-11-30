-- Prove2me | solution 1 for LiCriterion.norm_sq_ineq_to_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:58:52.445477+00:00
-- url     : https://prove2.me/submissions/1d09e3ae-48ec-4653-9e8c-882fcafedb4d

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Theorems.hex_66.hex_4a.Thm_LiCriterion_norm_sq_diff
import Theorems.hex_04.hex_11.Thm_LiCriterion_sq_sub_expand

set_option autoImplicit false
open LiCriterion
open Complex Real
namespace LiCriterion
theorem _root_.solution (ρ : ℂ) : ‖ρ - 1‖ ^ 2 < ‖ρ‖ ^ 2 ↔ ρ.re > 1 / 2 := by
  rw [norm_sq_diff]
  have h1 : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
    have : ‖ρ‖ ^ 2 = Complex.normSq ρ := (Complex.normSq_eq_norm_sq ρ).symm
    simp [this, Complex.normSq_apply, sq]
  rw [h1]
  have h2 : (ρ - 1).re = ρ.re - 1 := by
    rw [sub_re, one_re]
  have h3 : (ρ - 1).im = ρ.im := by
    rw [sub_im, one_im]
    ring
  rw [h2, h3, sq_sub_expand]
  have h_simp : ρ.re ^ 2 - 2 * ρ.re * 1 + 1 ^ 2 = ρ.re ^ 2 - 2 * ρ.re + 1 := by ring
  rw [h_simp]
  constructor
  · intro h
    have h4 :
        (ρ.re ^ 2 - 2 * ρ.re + 1) + ρ.im ^ 2 < ρ.re ^ 2 + ρ.im ^ 2 ↔
          ρ.re ^ 2 - 2 * ρ.re + 1 < ρ.re ^ 2 :=
      add_lt_add_iff_right (ρ.im ^ 2)
    have h5 : ρ.re ^ 2 - 2 * ρ.re + 1 < ρ.re ^ 2 := by
      simpa [h4] using h
    have h7 : 1 < 2 * ρ.re := by linarith
    have h8 : 1 / 2 < ρ.re := by
      rw [div_lt_iff₀ two_pos, mul_comm]
      exact h7
    exact h8
  · intro h
    have h4 :
        (ρ.re ^ 2 - 2 * ρ.re + 1) + ρ.im ^ 2 < ρ.re ^ 2 + ρ.im ^ 2 ↔
          ρ.re ^ 2 - 2 * ρ.re + 1 < ρ.re ^ 2 :=
      add_lt_add_iff_right (ρ.im ^ 2)
    rw [h4]
    have h5 : 1 / 2 < ρ.re := h
    rw [div_lt_iff₀ two_pos, mul_comm] at h5
    have h6 : 1 < 2 * ρ.re := h5
    have h8 : ρ.re ^ 2 - 2 * ρ.re + 1 < ρ.re ^ 2 := by linarith
    exact h8
end LiCriterion
