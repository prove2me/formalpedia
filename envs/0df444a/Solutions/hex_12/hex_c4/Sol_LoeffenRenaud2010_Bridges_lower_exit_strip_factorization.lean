-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.lower_exit_strip_factorization
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:21:06.985839+00:00
-- url     : https://prove2.me/submissions/73537a8e-ad91-4350-8284-bd815f5d728d

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory
set_option autoImplicit false

theorem solution (ψ W : ℝ → ℝ) (q φ θ x : ℝ) :
    Real.exp (θ*x) * (1 + (q-ψ θ) * ∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) -
      (q-ψ θ)/(φ-θ)*W x =
    Real.exp (θ*x) + (q-ψ θ) * (∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y) -
      (q-ψ θ)/(φ-θ)*W x := by
  have H : (∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y) =
      Real.exp (θ*x) * ∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    have h : θ*(x-y) = θ*x + -θ*y := by ring
    rw [h, Real.exp_add, mul_assoc]
  rw [H]
  ring
