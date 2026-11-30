-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_closedBall_tsum_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T14:47:38.467322+00:00
-- url     : https://prove2.me/submissions/30ecf555-1851-4833-a36a-ee8e6c6f66ff

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Pow



/-! A power series with rapidly decreasing coefficients is smooth on the closed unit disk. -/
namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- rapidly decreasing sequences -/
def PSRapid (a : ℕ → ℂ) : Prop := ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * (n : ℝ) ^ m ≤ C

noncomputable def psShift (a : ℕ → ℂ) : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) * a (n + 1)

lemma PSRapid.shift {a : ℕ → ℂ} (ha : PSRapid a) : PSRapid (psShift a) := by
  intro m
  obtain ⟨C, hC⟩ := ha (m + 1)
  refine ⟨C, fun n => ?_⟩
  have h := hC (n + 1)
  simp only [psShift, norm_mul, Complex.norm_natCast]
  have h1 : (n : ℝ) ^ m ≤ ((n + 1 : ℕ) : ℝ) ^ m := by
    apply pow_le_pow_left₀ (by positivity); push_cast; linarith
  calc ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ * (n : ℝ) ^ m
      ≤ ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ m := by gcongr
    _ = ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (m + 1) := by ring
    _ ≤ C := h

lemma PSRapid.summable_norm {a : ℕ → ℂ} (ha : PSRapid a) : Summable fun n => ‖a n‖ := by
  obtain ⟨C, hC⟩ := ha 2
  obtain ⟨C0, hC0⟩ := ha 0
  have hs : Summable fun n : ℕ => (max C C0) * (1 / ((n : ℝ) + 1) ^ 2) * 4 := by
    apply Summable.mul_right
    apply Summable.mul_left
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : ‖a 0‖ ≤ max C C0 := le_trans (by simpa using hC0 0) (le_max_right _ _)
    norm_num
    nlinarith [norm_nonneg (a 0)]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := hC n
    have hpos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have hle : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hpos]
    have hCm : 0 ≤ max C C0 := by
      have := hC0 0; simp at this; exact le_trans (by positivity) (le_trans this (le_max_right _ _))
    calc ‖a n‖ * ((n : ℝ) + 1) ^ 2 ≤ ‖a n‖ * (4 * (n : ℝ) ^ 2) := by gcongr
      _ = 4 * (‖a n‖ * (n : ℝ) ^ 2) := by ring
      _ ≤ 4 * max C C0 := by nlinarith [le_max_left C C0]
      _ = max C C0 * 4 := by ring

noncomputable def psSum (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, a n * z ^ n

lemma PSRapid.continuousOn {a : ℕ → ℂ} (ha : PSRapid a) :
    ContinuousOn (psSum a) (closedBall 0 1) := by
  apply continuousOn_tsum (u := fun n => ‖a n‖) (fun n => (continuous_const.mul
    (continuous_pow n)).continuousOn) ha.summable_norm
  intro n z hz
  simp only [mem_closedBall, dist_zero_right] at hz
  show ‖a n * z ^ n‖ ≤ ‖a n‖
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma PSRapid.hasDerivAt {a : ℕ → ℂ} (ha : PSRapid a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (psSum a) (psSum (psShift a) z) z := by
  have hsum : Summable fun n => ‖((n : ℕ) : ℂ) * a n‖ := by
    obtain hs := ha.shift.summable_norm
    have := (summable_nat_add_iff 1).mpr hs
    rw [← summable_nat_add_iff 1]
    refine hs.congr fun n => ?_
    simp [psShift]
  have h := hasDerivAt_tsum_of_isPreconnected (u := fun n => ‖((n : ℕ) : ℂ) * a n‖)
    (g := fun n w => a n * w ^ n) (g' := fun n w => a n * (((n : ℕ) : ℂ) * w ^ (n - 1)))
    (t := ball (0 : ℂ) 1) (y₀ := 0) hsum isOpen_ball (convex_ball _ _).isPreconnected
    (fun n w _ => (hasDerivAt_pow n w).const_mul (a n)) ?_ (mem_ball_self one_pos) ?_ hz
  · have heq : (∑' n, a n * (((n : ℕ) : ℂ) * z ^ (n - 1))) = psSum (psShift a) z := by
      rw [tsum_eq_zero_add']
      · simp only [psSum, psShift, Nat.cast_zero, mul_zero, zero_mul, zero_add, add_tsub_cancel_right]
        congr 1; ext n; ring
      · simp only [add_tsub_cancel_right]
        have hs2 := ha.shift.summable_norm
        refine Summable.of_norm_bounded hs2 fun n => ?_
        simp only [psShift, norm_mul, norm_pow, Complex.norm_natCast]
        have hz' : ‖z‖ ≤ 1 := le_of_lt (by simpa using hz)
        calc ‖a (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * ‖z‖ ^ n)
            ≤ ‖a (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * 1) := by
              gcongr; exact pow_le_one₀ (norm_nonneg _) hz'
          _ = ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ := by ring
    rw [← heq]; exact h
  · intro n w hw
    have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa using hw)
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    calc ‖a n‖ * (‖((n : ℕ) : ℂ)‖ * ‖w‖ ^ (n - 1)) ≤ ‖a n‖ * (‖((n : ℕ) : ℂ)‖ * 1) := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hw'
      _ = ‖((n : ℕ) : ℂ)‖ * ‖a n‖ := by ring
  · refine Summable.of_norm_bounded ha.summable_norm fun n => ?_
    rcases n with _ | n <;> simp

lemma PSRapid.hasFDerivWithinAt {a : ℕ → ℂ} (ha : PSRapid a) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    HasFDerivWithinAt (psSum a) (ContinuousLinearMap.lsmul ℝ ℂ (psSum (psShift a) z))
      (closedBall 0 1) z := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfd : ∀ y ∈ ball (0 : ℂ) 1, HasFDerivAt (psSum a)
      (ContinuousLinearMap.lsmul ℝ ℂ (psSum (psShift a) y)) y := by
    intro y hy
    have := (ha.hasDerivAt hy).hasFDerivAt.restrictScalars ℝ
    have e : (ContinuousLinearMap.lsmul ℝ ℂ (psSum (psShift a) y) : ℂ →L[ℝ] ℂ) =
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (psSum (psShift a) y)).restrictScalars ℝ) :=
      ContinuousLinearMap.ext (fun v => by simp [mul_comm])
    rw [e]; exact this
  rw [← hcl]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
  · exact fun y hy => (hfd y hy).differentiableAt.differentiableWithinAt
  · exact convex_ball _ _
  · exact isOpen_ball
  · intro y hy
    rw [hcl] at hy
    exact (ha.continuousOn y hy).mono ball_subset_closedBall
  · have hc : Tendsto (fun y => (ContinuousLinearMap.lsmul ℝ ℂ (psSum (psShift a) y) : ℂ →L[ℝ] ℂ))
        (𝓝[ball 0 1] z) (𝓝 (ContinuousLinearMap.lsmul ℝ ℂ (psSum (psShift a) z) : ℂ →L[ℝ] ℂ)) := by
      apply ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).continuous.tendsto _).comp
      exact ((ha.shift.continuousOn z hz).mono ball_subset_closedBall).tendsto
    apply hc.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hfd y hy).fderiv.symm

lemma PSRapid.contDiffOn_nat (m : ℕ) : ∀ a : ℕ → ℂ, PSRapid a →
    ContDiffOn ℝ m (psSum a) (closedBall 0 1) := by
  have hU : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  induction m with
  | zero => intro a ha; exact contDiffOn_zero.mpr ha.continuousOn
  | succ m ih =>
    intro a ha
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨fun z hz => (ha.hasFDerivWithinAt hz).differentiableWithinAt, by simp, ?_⟩
    have h2 : ContDiffOn ℝ m (fun z => ContinuousLinearMap.lsmul ℝ ℂ (psSum (psShift a) z))
        (closedBall 0 1) :=
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn (ih _ ha.shift)
    apply h2.congr
    intro z hz
    exact (ha.hasFDerivWithinAt hz).fderivWithin (hU z hz)

theorem contDiffOn_closedBall_tsum_mul_pow_aux (a : ℕ → ℂ)
    (ha : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * (n : ℝ) ^ m ≤ C) :
    ContDiffOn ℝ ∞ (fun z : ℂ => ∑' n, a n * z ^ n) (closedBall 0 1) ∧
      DifferentiableOn ℂ (fun z : ℂ => ∑' n, a n * z ^ n) (ball 0 1) := by
  have ha' : PSRapid a := ha
  refine ⟨contDiffOn_infty.mpr fun m => PSRapid.contDiffOn_nat m a ha', ?_⟩
  intro z hz
  exact (ha'.hasDerivAt hz).differentiableAt.differentiableWithinAt

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (a : ℕ → ℂ)
    (ha : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * (n : ℝ) ^ m ≤ C) :
    ContDiffOn ℝ ∞ (fun z : ℂ => ∑' n, a n * z ^ n) (closedBall 0 1) ∧
      DifferentiableOn ℂ (fun z : ℂ => ∑' n, a n * z ^ n) (ball 0 1) :=
  contDiffOn_closedBall_tsum_mul_pow_aux a ha
