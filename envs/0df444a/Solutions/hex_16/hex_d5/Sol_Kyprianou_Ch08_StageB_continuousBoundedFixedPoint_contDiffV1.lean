-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.continuousBoundedFixedPoint_contDiffV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:33:27.11867+00:00
-- url     : https://prove2.me/submissions/cd18f4f3-90db-4332-a666-7b88deb33a0e

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem solution
    (T : (ℝ → ℝ) → (ℝ → ℝ)) (v g : ℝ → ℝ) (n : ℕ) (ρ M : ℝ) (C : ℕ → ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hTsub : ∀ f h : ℝ → ℝ, Continuous f → Continuous h →
      (∃ B : ℝ, ∀ x, ‖f x‖ ≤ B) → (∃ B : ℝ, ∀ x, ‖h x‖ ≤ B) →
      T (f-h) = T f - T h)
    (hTcont : ∀ (f : ℝ → ℝ) (B : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ B) →
      Continuous (T f) ∧ ∀ x, ‖T f x‖ ≤ ρ * B)
    (hTdiff : ∀ (f : ℝ → ℝ) (B : ℕ → ℝ), ContDiff ℝ n f →
      (∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ B j) →
      ContDiff ℝ n (T f) ∧ ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (T f) x‖ ≤ ρ * B j)
    (hvc : Continuous v) (hvb : ∀ x, ‖v x‖ ≤ M)
    (hg : ContDiff ℝ n g) (hgb : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j g x‖ ≤ C j)
    (hfix : v = g + T v) : ContDiff ℝ n v := by
  let D : ℕ → ℝ → ℝ := fun k => T^[k] v
  let F : ℕ → ℝ → ℝ := fun k => T^[k] g
  have hD0 : D 0 = v := rfl
  have hF0 : F 0 = g := rfl
  have hDsucc (k : ℕ) : D (k+1) = T (D k) := Function.iterate_succ_apply' T k v
  have hFsucc (k : ℕ) : F (k+1) = T (F k) := Function.iterate_succ_apply' T k g
  have hD (k : ℕ) : Continuous (D k) ∧ ∀ x, ‖D k x‖ ≤ ρ^k * M := by
    induction k with
    | zero => simpa only [hD0, pow_zero, one_mul] using And.intro hvc hvb
    | succ k ih =>
      rw [hDsucc]
      simpa only [pow_succ, mul_assoc, mul_left_comm ρ] using hTcont (D k) (ρ^k * M) ih.1 ih.2
  have hF (k : ℕ) : ContDiff ℝ n (F k) ∧ ∀ j ≤ n, ∀ x,
      ‖iteratedDeriv j (F k) x‖ ≤ ρ^k * C j := by
    induction k with
    | zero => simpa only [hF0, pow_zero, one_mul] using And.intro hg hgb
    | succ k ih =>
      rw [hFsucc]
      simpa only [pow_succ, mul_assoc, mul_left_comm ρ] using hTdiff (F k) (fun j => ρ^k * C j) ih.1 ih.2
  have hFD (k : ℕ) : F k = D k - D (k+1) := by
    induction k with
    | zero =>
      rw [hF0, hDsucc 0, hD0]
      calc
        _ = g + T v - T v := (add_sub_cancel_right g (T v)).symm
        _ = _ := congrArg (fun z : ℝ → ℝ => z - T v) hfix.symm
    | succ k ih =>
      rw [hFsucc, ih, hTsub _ _ (hD k).1 (hD (k+1)).1 ⟨_, (hD k).2⟩ ⟨_, (hD (k+1)).2⟩]
      rw [← hDsucc, ← hDsucc]
  have hSumD (x : ℝ) (k : ℕ) : (∑ i ∈ Finset.range k, F i x) = v x - D k x := by
    induction k with
    | zero => simp [hD0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hFD k]
      simp only [Pi.sub_apply]
      ring
  have hGC (j : ℕ) : Summable (fun k : ℕ => ρ^k * C j) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_right _
  have hSumm (x : ℝ) : Summable (fun k => F k x) := by
    exact (hGC 0).of_norm_bounded (fun k => by simpa only [iteratedDeriv_zero] using (hF k).2 0 (Nat.zero_le n) x)
  have hDlim (x : ℝ) : Tendsto (fun k : ℕ => D k x) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hD k).2 x)
      (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const M)
  have hEq : v = fun x => ∑' k, F k x := by
    funext x
    have hh : Tendsto (fun k => ∑ i ∈ Finset.range k, F i x) atTop (𝓝 (v x)) := by
      simp_rw [hSumD]
      simpa only [sub_zero] using (hDlim x).const_sub (v x)
    exact tendsto_nhds_unique hh (hSumm x).hasSum.tendsto_sum_nat
  rw [hEq]
  have hSmooth : ContDiff ℝ (n : ℕ∞) (fun x => ∑' k, F k x) := by
    refine contDiff_tsum (fun k => (hF k).1) (v := fun j k => ρ^k * C j)
      (fun j _ => hGC j) ?_
    intro j k x hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hF k).2 j (by exact_mod_cast hj) x
  exact hSmooth



