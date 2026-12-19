-- Prove2me | solution 1 for mo_160467
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:41:31.775009+00:00
-- url     : https://prove2.me/submissions/6182d55d-b4b4-4472-844e-834b6ddc8604

import Mathlib
set_option autoImplicit false

namespace Mo160467
theorem main : ∀ (α β : ℂ) (i j : ℤ), α ≠ 0 → β ≠ 0 → i ≠ 0 → j ≠ 0 → i ≠ j →
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1)) ∧
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i = 0 ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₁ * α ^ i + c₂ * β ^ i = c₁ + c₂ ∧ c₁ * α ^ j + c₂ * β ^ j = c₁ + c₂) := by
  intro α β i j _ _ _ _ _
  generalize α ^ i = A
  generalize β ^ i = B
  generalize α ^ j = C
  generalize β ^ j = D
  refine ⟨by ring, ?_, ?_⟩
  · intro h
    by_cases hA : A - 1 = 0
    · by_cases hB : B - 1 = 0
      · by_cases hC : C - 1 = 0
        · by_cases hD : D - 1 = 0
          · exact ⟨1, 0, Or.inl one_ne_zero, by linear_combination hA, by linear_combination hC⟩
          · exact ⟨D - 1, -(C - 1), Or.inl hD, by linear_combination (D - 1) * hA - (C - 1) * hB, by linear_combination 0⟩
        · exact ⟨D - 1, -(C - 1), Or.inr (neg_ne_zero.mpr hC), by linear_combination (D - 1) * hA - (C - 1) * hB, by linear_combination 0⟩
      · refine ⟨B - 1, -(A - 1), Or.inl hB, by linear_combination 0, ?_⟩
        linear_combination (-1 : ℂ) * h
    · refine ⟨B - 1, -(A - 1), Or.inr (neg_ne_zero.mpr hA), by linear_combination 0, ?_⟩
      linear_combination (-1 : ℂ) * h
  · rintro ⟨c₁, c₂, hc, h1, h2⟩
    have e1 : c₁ * (A - 1) + c₂ * (B - 1) = 0 := by linear_combination h1
    have e2 : c₁ * (C - 1) + c₂ * (D - 1) = 0 := by linear_combination h2
    have k1 : c₁ * (A * D - C * B + B - D + C - A) = 0 := by
      linear_combination (D - 1) * e1 - (B - 1) * e2
    have k2 : c₂ * (A * D - C * B + B - D + C - A) = 0 := by
      linear_combination (-(C - 1)) * e1 + (A - 1) * e2
    rcases hc with hc | hc
    · exact (mul_eq_zero.mp k1).resolve_left hc
    · exact (mul_eq_zero.mp k2).resolve_left hc
end Mo160467

theorem solution : ∀ (α β : ℂ) (i j : ℤ), α ≠ 0 → β ≠ 0 → i ≠ 0 → j ≠ 0 → i ≠ j →
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i =
      (α ^ i - 1) * (β ^ j - 1) - (β ^ i - 1) * (α ^ j - 1)) ∧
    (α ^ i * β ^ j - α ^ j * β ^ i + β ^ i - β ^ j + α ^ j - α ^ i = 0 ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₁ * α ^ i + c₂ * β ^ i = c₁ + c₂ ∧ c₁ * α ^ j + c₂ * β ^ j = c₁ + c₂) :=
  Mo160467.main
