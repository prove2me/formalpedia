-- Prove2me | solution 1 for Noba2018.Periodic.compensatedKernelPos
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:15:32.69848+00:00
-- url     : https://prove2.me/submissions/723cf485-0d65-46be-80bc-3cc3b9ec9e18

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import Theorems.hex_7a.hex_33.Thm_Noba2018_Periodic_expDividedDifference

open Noba2018.Periodic

open MeasureTheory Set
open scoped Interval
noncomputable section
set_option autoImplicit false

theorem solution (a s j : ℝ) (ha : 0 < a) (hs : 0 < s) (hsa : s ≠ a) (hj : 0 ≤ j) :
    0 ≤ (Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a := by
  have hp := expDividedDifference a s j
  have hq := expDividedDifference a 0 j
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul,zero_sub,neg_neg] at hq
  rw [hp,hq]
  have he : -(s-a)*(∫ u in (0:ℝ)..j, Real.exp (-s*u)*Real.exp (-a*(j-u)))/(s-a) =
      -(∫ u in (0:ℝ)..j, Real.exp (-s*u)*Real.exp (-a*(j-u))) := by
    field_simp [sub_ne_zero.mpr hsa] <;> ring
  rw [he,mul_div_cancel_left₀ _ ha.ne',neg_add_eq_sub]
  apply sub_nonneg.mpr
  have hc : Continuous (fun u : ℝ => Real.exp (-s*u)*Real.exp (-a*(j-u))) := by fun_prop
  have hd : Continuous (fun u : ℝ => Real.exp (-a*(j-u))) := by fun_prop
  refine intervalIntegral.integral_mono_on hj (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _) ?_
  intro u hu
  have huu : 0 ≤ u := hu.1
  have hulp : Real.exp (-s*u) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) huu)
  exact (mul_le_mul_of_nonneg_right hulp (Real.exp_pos _).le).trans (by rw [one_mul])

