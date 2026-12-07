-- Prove2me | solution 1 for Helfgott.hfun_scale_le_of_le_one_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T14:28:40.4515+00:00
-- url     : https://prove2.me/submissions/2d025b72-39f6-4d10-9f03-93d622317a5b

import Mathlib
import Definitions.hex_f0.hex_95.Def_Helfgott_GhatY
open Real Set MeasureTheory Filter Topology
open Helfgott

theorem solution {y w : ℝ} (hy : rexp 9 ≤ y) (hw : 0 < w)
    (hw1 : w ≤ 1) (hwy : rexp 9 ≤ w * y) :
    hfun (w * y) ≤ hfun y * (1 / w) := by
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 9) hy
  have hwy0 : 0 < w * y := by positivity
  have hwy_le : w * y ≤ y := by
    exact mul_le_of_le_one_left hy0.le hw1
  have hl : Real.log (w * y) ≤ Real.log y := Real.log_le_log hwy0 hwy_le
  have hl0 : 0 ≤ Real.log (w * y) := Real.log_nonneg (by
    have := Real.add_one_le_exp 9; linarith)
  have h6 : (w * y) ^ (-1 / 6 : ℝ) ≤ y ^ (-1 / 6 : ℝ) * (1 / w) := by
    rw [Real.mul_rpow hw.le hy0.le, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hw hw1 (by norm_num)
  have h3 : (w * y) ^ (-1 / 3 : ℝ) ≤ y ^ (-1 / 3 : ℝ) * (1 / w) := by
    rw [Real.mul_rpow hw.le hy0.le, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hw hw1 (by norm_num)
  have hp : Real.log (w * y) ^ (3 / 2 : ℝ) ≤ Real.log y ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hl0 hl (by norm_num)
  have hp0 : 0 ≤ Real.log (w * y) ^ (3 / 2 : ℝ) := by positivity
  unfold hfun
  have t1 : 0.276 * (w * y) ^ (-1 / 6 : ℝ) * Real.log (w * y) ^ (3 / 2 : ℝ) ≤
      0.276 * (y ^ (-1 / 6 : ℝ) * (1 / w)) * Real.log y ^ (3 / 2 : ℝ) := by
    gcongr
  have t2 : 1234 * (w * y) ^ (-1 / 3 : ℝ) * Real.log (w * y) ≤
      1234 * (y ^ (-1 / 3 : ℝ) * (1 / w)) * Real.log y := by
    gcongr
  nlinarith
