-- Prove2me | solution 1 for SymBoolFunc.norm_blaschke_le_four
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:55.160731+00:00
-- url     : https://prove2.me/submissions/a94996a3-64ed-4602-8ee7-ce26114e6ced

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace

section

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

/-- The Blaschke factor on `|w| = q^{-1/2}`: `|w - a| ≤ 4 |1 - ā w|` for `|a| ≤ q`,
`1/4 ≤ q < 1`. -/
theorem norm_blaschke_le_four__sol {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1) {a w : ℂ} (ha : ‖a‖ ≤ q)
    (hw : ‖w‖ ^ 2 = 1 / q) : ‖w - a‖ ≤ 4 * ‖1 - conj a * w‖ := by
  set s := Real.sqrt q with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s * s = q := Real.mul_self_sqrt (by linarith)
  have hs2 : 1 / 2 ≤ s := by
    rw [hs, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hq
  have hs1 : s < 1 := by nlinarith
  have hwn : ‖w‖ = 1 / s := by
    have h1 : ‖w‖ ^ 2 = (1 / s) ^ 2 := by rw [hw, div_pow, one_pow, sq, hss]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  -- the identity `|w - a|² = |1 - ā w|² + (|w|² - 1)(1 - |a|²)`
  have hid : ‖w - a‖ ^ 2 = ‖1 - conj a * w‖ ^ 2 + (‖w‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  set x := ‖a‖
  have hx0 : 0 ≤ x := norm_nonneg a
  have hlow : s - x ≤ s * ‖1 - conj a * w‖ := by
    have h1 : ‖conj a * w‖ = x / s := by rw [norm_mul, Complex.norm_conj, hwn]; ring
    have h2 : 1 - x / s ≤ ‖1 - conj a * w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (conj a * w)
      rw [norm_one, h1] at this; exact this
    have : s * (1 - x / s) = s - x := by field_simp
    nlinarith
  have hsx : 0 ≤ s - x := by nlinarith
  -- `(1 - s²)(1 - x²) ≤ 15 (s - x)²`
  have hkey : (1 - s ^ 2) * (1 - x ^ 2) ≤ 15 * (s - x) ^ 2 := by
    have hxs : x ≤ s ^ 2 := by rw [sq, hss]; exact ha
    have hF : 0 ≤ -1 - 2 * s + 13 * s ^ 2 - 2 * s ^ 3 - s ^ 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ s - 1 / 2) (by linarith : 0 ≤ 1 - s),
        mul_nonneg (mul_nonneg (by linarith : 0 ≤ s - 1 / 2) (by linarith : 0 ≤ 1 - s)) hs0.le]
    have hbr : 0 ≤ 15 * (2 * s - x - s ^ 2) - (1 - s ^ 2) * (x + s ^ 2) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - s) hs0.le]
    nlinarith [mul_nonneg (by linarith : 0 ≤ s ^ 2 - x) hbr, mul_nonneg (sq_nonneg (1 - s)) hF]
  have hgoal : ‖w - a‖ ^ 2 ≤ (4 * ‖1 - conj a * w‖) ^ 2 := by
    rw [hid, hwn, mul_pow]
    have h1 : (1 / s) ^ 2 - 1 = (1 - s ^ 2) / s ^ 2 := by field_simp
    rw [h1]
    have h2 : (1 - s ^ 2) / s ^ 2 * (1 - x ^ 2) ≤ 15 * ‖1 - conj a * w‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ hsx hlow 2]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hgoal

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_blaschke_le_four__sol := @SymBoolFunc.norm_blaschke_le_four__sol
