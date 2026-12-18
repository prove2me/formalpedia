-- Prove2me | solution 1 for AutobidInapprox.incumbent_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:29:56.095687+00:00
-- url     : https://prove2.me/submissions/d827ef25-3454-405e-9168-9688cf37119d

import Mathlib

theorem solution (ε μ β M : ℝ) (hε : 0 < ε) (hM : 0 < M) (T t₁ : ℕ)
    (x m : ℕ → ℝ) (hx : ∀ τ ∈ Finset.Icc (t₁ + 1) T, x τ ≤ 1)
    (hm : ∀ τ ∈ Finset.Icc (t₁ + 1) T, M ≤ m τ)
    (hros : μ * t₁ + ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) ≥
      ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) * ((1 + ε) / M * m τ) - β * T) :
    ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) ≤ (μ * t₁ + β * T) / ε ∧
      (μ = ε ^ 2 → β ≤ ε ^ 2 → t₁ ≤ T → ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) ≤ 2 * ε * T) := by
  set S := ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) with hS
  -- each payment factor is at least `1 + ε`
  have hge : (1 + ε) * S ≤ ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ) * ((1 + ε) / M * m τ) := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum (fun τ hτ => ?_)
    have h1 : 0 ≤ 1 - x τ := by linarith [hx τ hτ]
    have h2 : 1 + ε ≤ (1 + ε) / M * m τ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM]
      nlinarith [hm τ hτ]
    nlinarith
  have hmain : ε * S ≤ μ * t₁ + β * T := by linarith
  have h1 : S ≤ (μ * t₁ + β * T) / ε := by rw [le_div_iff₀ hε]; linarith
  refine ⟨h1, fun hμ hβ ht => ?_⟩
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have ht' : (t₁ : ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t₁ := Nat.cast_nonneg _
  have h3 : μ * t₁ + β * T ≤ 2 * ε ^ 2 * T := by
    rw [hμ]
    have : ε ^ 2 * (t₁ : ℝ) ≤ ε ^ 2 * T := mul_le_mul_of_nonneg_left ht' (by positivity)
    have : β * (T : ℝ) ≤ ε ^ 2 * T := mul_le_mul_of_nonneg_right hβ hT
    linarith
  have : ε * S ≤ ε * (2 * ε * T) := by nlinarith
  exact le_of_mul_le_mul_left this hε
