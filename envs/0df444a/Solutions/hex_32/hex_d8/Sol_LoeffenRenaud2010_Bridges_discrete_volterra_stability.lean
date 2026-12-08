-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.discrete_volterra_stability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:51:32.632898+00:00
-- url     : https://prove2.me/submissions/059e3456-3c24-456f-983b-ce453ab0f807

import Theorems.hex_3d.hex_86.Thm_LoeffenRenaud2010_Bridges_discrete_volterra_error_bound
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

theorem solution (a v w : ℕ → ℝ) (k : ℕ → ℕ → ℝ)
    (h M δ : ℝ) (N : ℕ) (hh : 0 ≤ h) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hk : ∀ n < N, ∀ i < n, 0 ≤ k n i ∧ k n i ≤ M)
    (hv : ∀ n < N, v n = a n + h * ∑ i ∈ Finset.range n, k n i * v i)
    (hw : ∀ n < N, |w n - (a n + h * ∑ i ∈ Finset.range n, k n i * w i)| ≤ δ) :
    ∀ n < N, |v n - w n| ≤ δ * Real.exp ((n : ℝ)*h*M) := by
  let e (n : ℕ) := if n < N then |v n-w n| else 0
  have he (n : ℕ) : 0 ≤ e n := by dsimp [e]; split <;> positivity
  have heRec (n : ℕ) : e n ≤ δ + (h*M) * ∑ i ∈ Finset.range n, e i := by
    by_cases hn : n < N
    · simp only [e, if_pos hn]
      have hEq : v n - w n =
          h * (∑ i ∈ Finset.range n, k n i * (v i-w i)) -
            (w n - (a n + h * ∑ i ∈ Finset.range n, k n i * w i)) := by
        rw [hv n hn]
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hEq]
      have hBound : |∑ i ∈ Finset.range n, k n i * (v i-w i)| ≤
          M * ∑ i ∈ Finset.range n, e i := by
        rw [Finset.mul_sum]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        have hin := Finset.mem_range.mp hi
        have hK := hk n hn i hin
        rw [abs_mul, abs_of_nonneg hK.1, show e i = |v i-w i| from if_pos (hin.trans hn)]
        exact mul_le_mul_of_nonneg_right hK.2 (abs_nonneg _)
      calc
        _ ≤ |h * ∑ i ∈ Finset.range n, k n i * (v i-w i)| +
            |w n - (a n + h * ∑ i ∈ Finset.range n, k n i * w i)| := by
              rw [sub_eq_add_neg
                (h * ∑ i ∈ Finset.range n, k n i * (v i-w i))
                (w n - (a n + h * ∑ i ∈ Finset.range n, k n i * w i))]
              simpa only [abs_neg] using abs_add_le
                (h * ∑ i ∈ Finset.range n, k n i * (v i-w i))
                (-(w n - (a n + h * ∑ i ∈ Finset.range n, k n i * w i)))
        _ ≤ h * (M * ∑ i ∈ Finset.range n, e i) + δ := by
          rw [abs_mul, abs_of_nonneg hh]
          exact add_le_add (mul_le_mul_of_nonneg_left hBound hh) (hw n hn)
        _ = _ := by
          rw [show (∑ i ∈ Finset.range n, (if i < N then |v i-w i| else 0)) =
              ∑ i ∈ Finset.range n, e i from rfl]
          ring
    · rw [show e n = 0 from if_neg hn]
      exact add_nonneg hδ (mul_nonneg (mul_nonneg hh hM)
        (Finset.sum_nonneg (fun i _ => he i)))
  intro n hn
  calc
    |v n - w n| = e n := (if_pos hn).symm
    _ ≤ δ * (1+h*M)^n := LoeffenRenaud2010.Bridges.discrete_volterra_error_bound e δ (h*M) (mul_nonneg hh hM) heRec n
    _ ≤ δ * Real.exp ((n : ℝ)*h*M) := by
      apply mul_le_mul_of_nonneg_left _ hδ
      rw [mul_assoc, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (h*M)) _
