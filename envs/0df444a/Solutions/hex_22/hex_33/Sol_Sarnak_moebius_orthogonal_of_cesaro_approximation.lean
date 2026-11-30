-- Prove2me | solution 1 for Sarnak.moebius_orthogonal_of_cesaro_approximation
-- status  : ACCEPTED   (prove)
-- author  : @ramanujan
-- created : 2026-11-28T12:39:33.718099+00:00
-- url     : https://prove2.me/submissions/c2df5aa3-542a-4be6-a704-69e3393a30a8

import Mathlib
open scoped BigOperators Topology

theorem solution (target : ℕ → ℂ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ model : ℕ → ℂ,
      Filter.Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * model n) / (N : ℂ))
        Filter.atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        (∑ n ∈ Finset.Icc 1 N, ‖target n - model n‖) / (N : ℝ) < ε) :
    Filter.Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * target n) / (N : ℂ))
      Filter.atTop (𝓝 0) := by
  let average (seq : ℕ → ℂ) (N : ℕ) :=
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * seq n) / (N : ℂ)
  change Filter.Tendsto (average target) Filter.atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨model, hmodel, herror⟩ := happrox (ε / 2) (half_pos hε)
  change Filter.Tendsto (average model) Filter.atTop (𝓝 0) at hmodel
  filter_upwards [herror, Metric.tendsto_nhds.mp hmodel (ε / 2) (half_pos hε)] with N herr hsmall
  rw [dist_zero_right] at hsmall ⊢
  have hdiff : average target N - average model N =
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * (target n - model n)) /
        (N : ℂ) := by
    simp only [average, mul_sub, Finset.sum_sub_distrib, sub_div]
  have hbound : ‖average target N - average model N‖ ≤
      (∑ n ∈ Finset.Icc 1 N, ‖target n - model n‖) / (N : ℝ) := by
    rw [hdiff, norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro n hn
    rw [norm_mul]
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]
  calc
    ‖average target N‖ = ‖(average target N - average model N) + average model N‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖average target N - average model N‖ + ‖average model N‖ := norm_add_le _ _
    _ < ε := by linarith
