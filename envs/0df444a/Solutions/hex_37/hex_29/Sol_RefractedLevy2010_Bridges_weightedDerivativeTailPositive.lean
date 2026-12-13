-- Prove2me | solution 1 for RefractedLevy2010.Bridges.weightedDerivativeTailPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:49:49.268055+00:00
-- url     : https://prove2.me/submissions/ea1af3b3-5af9-47d0-8294-9320558f47fa

import Mathlib

open MeasureTheory Set Filter

theorem solution (W : ℝ → ℝ) (r b : ℝ) (hb : 0 < b) (hr : 0 ≤ r)
    (hc : ContDiffOn ℝ 1 W (Ioi 0))
    (hm : MonotoneOn W (Ioi 0))
    (hinc : ∃ x > b, W b < W x)
    (hInt : IntegrableOn (fun y => Real.exp (-r*y)*deriv W y) (Ioi b)) :
    0 < ∫ y in Ioi b, Real.exp (-r*y)*deriv W y := by
  let f : ℝ → ℝ := fun y => Real.exp (-r*y)*deriv W y
  have hdiff := hc.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hDc (y : ℝ) (hy : 0 < y) : DifferentiableAt ℝ W y :=
    (hdiff y hy).differentiableAt (Ioi_mem_nhds hy)
  have hn (y : ℝ) (hy : 0 < y) : 0 ≤ deriv W y :=
    hm.derivWithin_nonneg (x := y) |>.trans_eq
      (derivWithin_of_mem_nhds (Ioi_mem_nhds hy))
  have hf0 (y : ℝ) (hy : y ∈ Ioi b) : 0 ≤ f y :=
    mul_nonneg (Real.exp_pos _).le (hn y (hb.trans hy))
  obtain ⟨x,hx,hi⟩ := hinc
  have hx0 := hb.trans hx
  have hcD : ContinuousOn (deriv W) (Ioi 0) :=
    hc.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hcon : ContinuousOn f (Icc b x) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcD).mono
      (fun y hy => hb.trans_le hy.1)
  have hA : IntervalIntegrable (deriv W) volume b x :=
    (hcD.mono (fun y hy => hb.trans_le hy.1)).intervalIntegrable_of_Icc hx.le
  have hF : (∫ y in b..x, deriv W y) = W x-W b :=
    intervalIntegral.integral_deriv_eq_sub
      (fun y hy => by rw [uIcc_of_le hx.le] at hy; exact hDc y (hb.trans_le hy.1)) hA
  have hsmall : (Real.exp (-r*x))*(W x-W b) ≤ ∫ y in b..x, f y := by
    rw [← hF, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hx.le (hA.const_mul _) (hcon.intervalIntegrable_of_Icc hx.le)
    intro y hy
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hn y (hb.trans_le hy.1))
    exact mul_le_mul_of_nonpos_left hy.2 (neg_nonpos.mpr hr)
  have hle : (∫ y in b..x, f y) ≤ ∫ y in Ioi b, f y := by
    rw [intervalIntegral.integral_of_le hx.le]
    exact setIntegral_mono_set hInt
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf0))
      (Eventually.of_forall fun _ hy => hy.1)
  exact (mul_pos (Real.exp_pos _) (sub_pos.mpr hi)).trans_le (hsmall.trans hle)
