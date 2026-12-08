-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.continuous_on_nonnegative_volterra_convolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:21:30.618411+00:00
-- url     : https://prove2.me/submissions/336e33ae-48d0-4e0e-aaa6-404be36f487a

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open MeasureTheory Set
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun x : ℝ => ∫ y in (0 : ℝ)..x, f (x-y) * g y) (Ici 0) := by
  let F (x y : ℝ) := f (max 0 (x - x*y)) * g (max 0 (x*y))
  have hfc : Continuous (fun x : ℝ => f (max 0 x)) :=
    hf.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hgc : Continuous (fun x : ℝ => g (max 0 x)) :=
    hg.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hF : Continuous (Function.uncurry F) := by
    have H₁ : Continuous (fun p : ℝ × ℝ => f (max 0 (p.1 - p.1*p.2))) :=
      hfc.comp (by fun_prop)
    have H₂ : Continuous (fun p : ℝ × ℝ => g (max 0 (p.1*p.2))) :=
      hgc.comp (by fun_prop)
    exact H₁.mul H₂
  have H := continuous_parametric_integral_of_continuous
    (μ := volume) hF (isCompact_Icc (α := ℝ) (a := 0) (b := 1))
  have hp := continuous_id.mul H
  apply hp.continuousOn.congr
  intro x hx
  have hx0 : 0 ≤ x := hx
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1) (fun y : ℝ => f (x-y) * g y) x
  simp only [smul_eq_mul, mul_zero, mul_one] at hcomp
  change (∫ y in (0 : ℝ)..x, f (x-y) * g y) = x * ∫ y in Icc (0 : ℝ) 1, F x y
  rw [← hcomp, intervalIntegral.integral_of_le zero_le_one]
  rw [integral_Icc_eq_integral_Ioc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have Hxy : 0 ≤ x*y := mul_nonneg hx0 hy.1.le
  have Hxxy : 0 ≤ x - x*y := sub_nonneg.mpr (mul_le_of_le_one_right hx0 hy.2)
  simp [F, max_eq_right Hxy, max_eq_right Hxxy]
