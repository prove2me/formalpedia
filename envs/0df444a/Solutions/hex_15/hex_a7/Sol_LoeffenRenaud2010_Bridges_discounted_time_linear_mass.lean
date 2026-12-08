-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.discounted_time_linear_mass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:55:41.656991+00:00
-- url     : https://prove2.me/submissions/f4e3405a-5a5b-4cf4-8e88-f5e2d6622bff

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution (μ : Measure ℝ≥0) (m : ℝ≥0∞) (hm : m < ⊤)
    (hμ : ∀ n : ℕ, μ (Iic ((n+1 : ℕ) : ℝ≥0)) ≤ ((n+1 : ℕ) : ℝ≥0∞) * m)
    (a : ℝ) (ha : 0 < a) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-a * (t : ℝ))) ∂μ) < ⊤ := by
  let r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(a/2)))
  have hr : r < 1 := by
    change ENNReal.ofReal _ < 1
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.exp_lt_one_iff.mpr (by linarith))
  let g (n : ℕ) : ℝ≥0 → ℝ≥0∞ :=
    (Iic ((n+1 : ℕ) : ℝ≥0)).indicator (fun _ => r^n * r^n)
  have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator measurableSet_Iic
  have hp (n : ℕ) : r^n * r^n = ENNReal.ofReal (Real.exp (-a * (n : ℝ))) := by
    rw [← pow_add]
    dsimp [r]
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hpoint (t : ℝ≥0) : ENNReal.ofReal (Real.exp (-a * (t : ℝ))) ≤ ∑' n, g n t := by
    let n := ⌊t⌋₊
    have hl : (n : ℝ≥0) ≤ t := Nat.floor_le (zero_le : 0 ≤ t)
    have hu : t ≤ ((n+1 : ℕ) : ℝ≥0) := by simpa [n, Nat.cast_add] using (Nat.lt_floor_add_one t).le
    apply le_trans _ (ENNReal.le_tsum n)
    rw [show g n t = r^n * r^n from Set.indicator_of_mem (show t ∈ Iic ((n+1 : ℕ) : ℝ≥0) from hu) _, hp]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by exact_mod_cast hl) (neg_nonpos.mpr ha.le)))
  have hsum : (∑' n : ℕ, r^n) < ⊤ := tsum_geometric_lt_top.mpr hr
  have hpoly (n : ℕ) : ((n+1 : ℕ) : ℝ≥0∞) * r^n ≤ ∑' i : ℕ, r^i := calc
    _ = ∑ _i ∈ Finset.range (n+1), r^n := by simp
    _ ≤ ∑ i ∈ Finset.range (n+1), r^i := by
      exact Finset.sum_le_sum (fun i hi =>
        pow_le_pow_right_of_le_one' hr.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ ≤ _ := ENNReal.sum_le_tsum _
  have hin (n : ℕ) : (∫⁻ t, g n t ∂μ) ≤ r^n * ((∑' i : ℕ, r^i) * m) := by
    rw [show g n = (Iic ((n+1 : ℕ) : ℝ≥0)).indicator (fun _ => r^n * r^n) by rfl,
      lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_apply_univ]
    calc
      _ ≤ (r^n * r^n) * (((n+1 : ℕ) : ℝ≥0∞) * m) := by gcongr; exact hμ n
      _ = r^n * (((n+1 : ℕ) : ℝ≥0∞) * r^n * m) := by ac_rfl
      _ ≤ _ := by gcongr; exact hpoly n
  calc
    _ ≤ ∫⁻ t, ∑' n, g n t ∂μ := lintegral_mono hpoint
    _ = ∑' n, ∫⁻ t, g n t ∂μ := lintegral_tsum (fun n => (hg n).aemeasurable)
    _ ≤ ∑' n : ℕ, r^n * ((∑' i : ℕ, r^i) * m) := ENNReal.tsum_le_tsum hin
    _ < ⊤ := by rw [ENNReal.tsum_mul_right]; exact ENNReal.mul_lt_top hsum (ENNReal.mul_lt_top hsum hm)
