-- Prove2me | solution 1 for LiCriterion.norm_sq_eq_to_re_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:33:38.024622+00:00
-- url     : https://prove2.me/submissions/66bc3163-74c4-407c-bdea-9d445db7ff1e

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Theorems.hex_66.hex_4a.Thm_LiCriterion_norm_sq_diff

set_option autoImplicit false
open LiCriterion
open Complex Real
namespace LiCriterion
theorem _root_.solution (ρ : ℂ) : ‖ρ - 1‖ ^ 2 = ‖ρ‖ ^ 2 ↔ ρ.re = 1 / 2 := by
  have hL : ‖ρ - 1‖ ^ 2 = (ρ.re - 1) ^ 2 + ρ.im ^ 2 := by
    have h := norm_sq_diff ρ 1
    simpa [sub_re, sub_im, one_re, one_im, sq] using h
  have hR : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
    have : ‖ρ‖ ^ 2 = Complex.normSq ρ := (Complex.normSq_eq_norm_sq ρ).symm
    simp [this, Complex.normSq_apply, sq]
  constructor
  · intro h
    have hsum : (ρ.re - 1) ^ 2 + ρ.im ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
      simpa [hL, hR] using h
    have h' : (ρ.re - 1) ^ 2 = ρ.re ^ 2 := add_right_cancel hsum
    have : ρ.re ^ 2 - 2 * ρ.re + 1 = ρ.re ^ 2 := by
      simpa [sub_sq] using h'
    have h2 : 2 * ρ.re = 1 := by linarith
    have : ρ.re = (1 : ℝ) / 2 := by
      have hmul : ρ.re * 2 = 1 := by simpa [mul_comm] using h2
      exact (eq_div_iff_mul_eq (two_ne_zero : (2 : ℝ) ≠ 0)).mpr hmul
    simpa [one_div] using this
  · intro h
    have h' : (ρ.re - 1) ^ 2 = ρ.re ^ 2 := by
      have : (1 / 2 - (1 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by norm_num
      simp only [h]
      ring
    simp only [hL, hR, h']
end LiCriterion
