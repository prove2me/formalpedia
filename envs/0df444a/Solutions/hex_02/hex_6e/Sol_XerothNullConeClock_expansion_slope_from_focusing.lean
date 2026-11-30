-- Prove2me | solution 1 for XerothNullConeClock.expansion_slope_from_focusing
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:29:24.229312+00:00
-- url     : https://prove2.me/submissions/02aab05e-7ac2-4266-aec7-795de260fac8

import Mathlib

open Set MeasureTheory

theorem solution (a b : ℝ) (hab : a ≤ b) (p Q : ℝ → ℝ)
    (hp : ∀ v ∈ Icc a b, 0 < p v)
    (hQ : ContinuousOn Q (Icc a b))
    (hd : ∀ v ∈ Icc a b, HasDerivAt (fun w => Real.log (p w)) (-Q v) v) :
    p b = p a * Real.exp (-(∫ v in a..b, Q v)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w => Real.log (p w)) (f' := fun v => -Q v)
    (fun v hv => hd v (by rwa [uIcc_of_le hab] at hv))
    (hQ.neg.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_neg] at h
  rw [← Real.exp_log (hp b (right_mem_Icc.mpr hab)),
    show Real.log (p b) = Real.log (p a) + -(∫ v in a..b, Q v) by linarith,
    Real.exp_add, Real.exp_log (hp a (left_mem_Icc.mpr hab))]
