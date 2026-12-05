-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.affineExponentialMultiplier_contDiffOn_iffV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:39:57.021885+00:00
-- url     : https://prove2.me/submissions/30f15a3b-acd3-4bbf-8601-79e16a2c50ae

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

theorem solution
    (F T : ℝ → ℝ) (a θ b : ℝ) (ha : a ≠ 0) (n : ℕ) (s : Set ℝ)
    (hEq : ∀ x ∈ s, T x = a * Real.exp (θ*x) * (F x + b)) :
    ContDiffOn ℝ n F s ↔ ContDiffOn ℝ n T s := by
  have hExp (v : ℝ) : ContDiffOn ℝ n (fun x : ℝ => Real.exp (v*x)) s :=
    (Real.contDiff_exp.comp (ContDiff.mul contDiff_const contDiff_id)).contDiffOn
  constructor
  · intro hF
    have h : ContDiffOn ℝ n (fun x : ℝ => a * Real.exp (θ*x) * (F x + b)) s :=
      (ContDiffOn.mul contDiffOn_const (hExp θ)).mul (hF.add contDiffOn_const)
    exact h.congr hEq
  · intro hT
    have h : ContDiffOn ℝ n (fun x : ℝ => a⁻¹ * Real.exp ((-θ)*x) * T x - b) s :=
      ((ContDiffOn.mul contDiffOn_const (hExp (-θ))).mul hT).sub contDiffOn_const
    refine h.congr ?_
    intro x hx
    have he : Real.exp ((-θ)*x) * Real.exp (θ*x) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rw [hEq x hx]
    have hr : a⁻¹ * Real.exp ((-θ)*x) * (a * Real.exp (θ*x) * (F x + b)) =
        (a⁻¹ * a) * (Real.exp ((-θ)*x) * Real.exp (θ*x)) * (F x+b) := by ring
    rw [hr, inv_mul_cancel₀ ha, he, one_mul, one_mul, add_sub_cancel_right]
