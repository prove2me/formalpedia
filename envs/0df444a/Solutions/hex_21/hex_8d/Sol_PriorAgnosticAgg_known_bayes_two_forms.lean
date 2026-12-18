-- Prove2me | solution 1 for PriorAgnosticAgg.known_bayes_two_forms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:57:43.27397+00:00
-- url     : https://prove2.me/submissions/497a4265-c58c-4538-bf25-7d879e0a9474

import Mathlib

namespace PriorAgnosticAgg

/-- The two expressions of the known-state Bayesian forecast `g(μ, x₁, x₂)` (arXiv:2604.24517v2,
Section 3.2, p. 12): for reports `x₁, x₂ ∈ (0,1)` and prior mean `μ ∈ (0,1)`,
`x₁x₂(1−μ) / (x₁x₂(1−μ) + (1−x₁)(1−x₂)μ) = 1 / (1 + ((1−x₁)/x₁)((1−x₂)/x₂) · μ/(1−μ))`. -/
theorem known_bayes_two_forms (μ x₁ x₂ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1) (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1)
    (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)
      = 1 / (1 + ((1 - x₁) / x₁) * ((1 - x₂) / x₂) * (μ / (1 - μ))) := by
  obtain ⟨a0, a1⟩ := hμ; obtain ⟨b0, b1⟩ := h₁; obtain ⟨c0, c1⟩ := h₂
  have e1 : (1 - μ) ≠ 0 := by linarith
  have e2 : x₁ ≠ 0 := by linarith
  have e3 : x₂ ≠ 0 := by linarith
  have hpos : 0 < x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ := by
    have : 0 < x₁ * x₂ * (1 - μ) := by have := mul_pos b0 c0; nlinarith
    have : 0 ≤ (1 - x₁) * (1 - x₂) * μ := by
      have := mul_nonneg (sub_nonneg.2 b1.le) (sub_nonneg.2 c1.le); nlinarith
    linarith
  rw [eq_div_iff (by
    have : 0 ≤ ((1 - x₁) / x₁) * ((1 - x₂) / x₂) * (μ / (1 - μ)) := by
      apply mul_nonneg; apply mul_nonneg <;> apply div_nonneg <;> linarith
      apply div_nonneg <;> linarith
    linarith)]
  field_simp

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (μ x₁ x₂ : ℝ) (hμ : μ ∈ Set.Ioo (0:ℝ) 1) (h₁ : x₁ ∈ Set.Ioo (0:ℝ) 1)
    (h₂ : x₂ ∈ Set.Ioo (0:ℝ) 1) :
    x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ)
      = 1 / (1 + ((1 - x₁) / x₁) * ((1 - x₂) / x₂) * (μ / (1 - μ))) :=
  known_bayes_two_forms μ x₁ x₂ hμ h₁ h₂
