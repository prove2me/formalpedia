-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.discountedIntegralEquationZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:07:46.20237+00:00
-- url     : https://prove2.me/submissions/de6728e0-f521-4465-99a1-a3faaa348a04

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
open MeasureTheory Set
open scoped Topology
set_option autoImplicit false

/-- Uniqueness of the continuous solution of the zero discounted stopped integral equation. -/
theorem solution (D : ℝ → ℝ) (hc : Continuous D)
    (h : ∀ t : ℝ, 0 ≤ t →
      (∫ u in (0:ℝ)..t, Real.exp (-u) * D u) + Real.exp (-t) * D t = 0) :
    ∀ t : ℝ, 0 ≤ t → D t = 0 := by
  let g : ℝ → ℝ := fun u => Real.exp (-u) * D u
  let H : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, g u
  have hg : Continuous g := (Real.continuous_exp.comp continuous_neg).mul hc
  have hH (x : ℝ) : HasDerivAt H (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter volume _) hg.continuousAt
  have hzero (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun t => Real.exp t * H t) 0 x := by
    have hh : H x + g x = 0 := h x hx
    have hd := (Real.hasDerivAt_exp x).mul (hH x)
    change HasDerivAt (fun t => Real.exp t * H t)
      (Real.exp x * H x + Real.exp x * g x) x at hd
    rw [← mul_add, hh, mul_zero] at hd
    exact hd
  intro t ht
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.exp x * H x) (f' := fun _ => (0:ℝ))
    (a := 0) (b := t)
    (fun x hx => hzero x (by rw [uIcc_of_le ht] at hx; exact hx.1))
    (continuous_const.intervalIntegrable 0 t)
  have hH0 : H 0 = 0 := by simp [H]
  simp only [intervalIntegral.integral_zero, hH0, mul_zero, sub_zero] at hi
  have hHt : H t = 0 := (mul_eq_zero.mp hi.symm).resolve_left (Real.exp_ne_zero t)
  have hh : H t + g t = 0 := h t ht
  rw [hHt, zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Real.exp_ne_zero (-t))
