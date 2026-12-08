-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.volterra_factorial_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:32:08.245547+00:00
-- url     : https://prove2.me/submissions/6967d37a-18a3-425e-97ff-dd6c80ca6588

import Theorems.hex_14.hex_87.Thm_LoeffenRenaud2010_Bridges_continuous_on_nonnegative_volterra_convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem solution (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (M C : ℝ)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hf : ContinuousOn f (Ici 0))
    (hfB : ∀ x ≥ (0 : ℝ), 0 ≤ f x ∧ f x ≤ M)
    (hF0c : ContinuousOn (F 0) (Ici 0))
    (hF0B : ∀ x ≥ (0 : ℝ), 0 ≤ F 0 x ∧ F 0 x ≤ C)
    (hstep : ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      F (n+1) x = ∫ y in (0 : ℝ)..x, F n (x-y) * f y) :
    ∀ n : ℕ, ContinuousOn (F n) (Ici 0) ∧
      ∀ x ≥ (0 : ℝ), 0 ≤ F n x ∧ F n x ≤ C * M^n * x^n / (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero =>
    exact ⟨hF0c, by simpa using hF0B⟩
  | succ n ih =>
    refine ⟨(LoeffenRenaud2010.Bridges.continuous_on_nonnegative_volterra_convolution (F n) f ih.1 hf).congr
      (fun x hx => hstep n x hx), ?_⟩
    intro x hx
    rw [hstep n x hx]
    constructor
    · exact intervalIntegral.integral_nonneg hx fun y hy =>
        mul_nonneg (ih.2 _ (sub_nonneg.mpr hy.2)).1 (hfB y hy.1).1
    let D : ℝ := C * M^n / (n.factorial : ℝ)
    have hD : 0 ≤ D := div_nonneg (mul_nonneg hC (pow_nonneg hM _)) (by positivity)
    have hfInt : IntervalIntegrable (fun y => F n (x-y) * f y) volume 0 x := by
      apply ContinuousOn.intervalIntegrable_of_Icc hx
      have hsm : MapsTo (fun y : ℝ => x-y) (Icc 0 x) (Ici 0) :=
        fun y hy => sub_nonneg.mpr hy.2
      have hsc : ContinuousOn (fun y : ℝ => x-y) (Icc 0 x) := by fun_prop
      exact (ih.1.comp hsc hsm).mul (hf.mono (fun _ hy => hy.1))
    have hcInt : IntervalIntegrable (fun y : ℝ => D*M*(x-y)^n) volume 0 x :=
      (by fun_prop : Continuous (fun y : ℝ => D*M*(x-y)^n)).intervalIntegrable 0 x
    calc
      _ ≤ ∫ y in (0 : ℝ)..x, D*M*(x-y)^n := by
        apply intervalIntegral.integral_mono_on hx hfInt hcInt
        intro y hy
        have hxy := sub_nonneg.mpr hy.2
        have HH : F n (x-y) ≤ D*(x-y)^n := by
          simpa only [D, div_mul_eq_mul_div] using (ih.2 _ hxy).2
        calc
          _ ≤ D*(x-y)^n*M := mul_le_mul HH (hfB y hy.1).2 (hfB y hy.1).1
            (mul_nonneg hD (pow_nonneg hxy _))
          _ = D*M*(x-y)^n := by ring
      _ = C * M^(n+1) * x^(n+1) / ((n+1).factorial : ℝ) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun y : ℝ => y^n) x]
        simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        dsimp [D]
        have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
        have hns : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        <;> ring
