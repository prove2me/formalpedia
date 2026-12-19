-- Prove2me | solution 2 for mo_160467
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:36.659134+00:00
-- url     : https://prove2.me/submissions/468c2e05-c181-4199-b75c-23a901b174c3

import Mathlib

/-!
# MathOverflow 160467: the determinant identity and the recurrence-value motivation

Source: https://mathoverflow.net/questions/160467
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For a quadratic with roots alpha, beta the question displays the identity
alpha^i beta^j - alpha^j beta^i + beta^i - beta^j + alpha^j - alpha^i =
det [[alpha^i - 1, beta^i - 1], [alpha^j - 1, beta^j - 1]],
and says that the nonvanishing of this quantity is equivalent to: the linear recurrence sequence
u_k = c1 alpha^k + c2 beta^k does not attain any value more than twice unless it is zero.
This file formalizes, for nonzero complex alpha, beta and nonzero integers i != j, (a) the
displayed identity and (b) its vanishing being equivalent to the existence of (c1, c2) != (0, 0)
with u_i = u_j = u_0 (a nonzero sequence attaining the value u_0 at the three indices 0, i, j).
The question's open problem (a condition on alpha, beta; decidability) is not formalized.
-/

namespace AM33_160467

private lemma key (a b c d : ℂ) :
    (a * d - b * c = 0) ↔ ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ * a + c₂ * b = 0 ∧ c₁ * c + c₂ * d = 0 := by
  constructor
  · intro h
    by_cases h1 : a ≠ 0 ∨ b ≠ 0
    · refine ⟨b, -a, ?_, by ring, by linear_combination (-1 : ℂ) * h⟩
      rcases h1 with h1 | h1
      · right; simpa using h1
      · left; exact h1
    · push_neg at h1
      obtain ⟨rfl, rfl⟩ := h1
      by_cases h2 : c ≠ 0 ∨ d ≠ 0
      · refine ⟨d, -c, ?_, by ring, by ring⟩
        rcases h2 with h2 | h2
        · right; simpa using h2
        · left; exact h2
      · refine ⟨1, 0, Or.inl one_ne_zero, by ring, ?_⟩
        push_neg at h2
        simp [h2.1]
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    rcases hne with hne | hne
    · apply mul_left_cancel₀ hne
      linear_combination d * h1 - b * h2
    · apply mul_left_cancel₀ hne
      linear_combination (-c) * h1 + a * h2

end AM33_160467

theorem solution : ∀ (α β : ℂ) (i j : ℤ), α ≠ 0 → β ≠ 0 → i ≠ 0 → j ≠ 0 → i ≠ j →
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1)) ∧
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i = 0 ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₁ * α ^ i + c₂ * β ^ i = c₁ + c₂ ∧ c₁ * α ^ j + c₂ * β ^ j = c₁ + c₂) := by
  intro α β i j _ _ _ _ _
  have e : α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1) := by ring
  refine ⟨e, ?_⟩
  rw [e, AM33_160467.key]
  constructor
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    exact ⟨c₁, c₂, hne, by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    exact ⟨c₁, c₂, hne, by linear_combination h1, by linear_combination h2⟩
