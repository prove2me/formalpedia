-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_11_pair_closure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:16:43.211972+00:00
-- url     : https://prove2.me/submissions/5b6318fb-4958-490f-a381-1293b357abbd

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem solution (A B c : ℂ) (hc : c ≠ 0) (H : Bool → Bool → Bool → Bool → ℂ)
    (hH : ∀ y₁ y₂ y₃ y₄ : Bool, H y₁ y₂ y₃ y₄ =
      if (y₁ = y₂ ∧ y₂ = y₃ ∧ y₃ = y₄) then A * B else c ^ 2) :
    (∀ y₁ y₂ y₃ : Bool, H y₁ y₂ y₃ false + H y₁ y₂ y₃ true =
      if (y₁ = y₂ ∧ y₂ = y₃) then A * B + c ^ 2 else 2 * c ^ 2) ∧
    (A * B = -c ^ 2 → ∀ y₁ y₂ y₃ : Bool,
      (H y₁ y₂ y₃ false + H y₁ y₂ y₃ true ≠ 0 ↔ ¬ (y₁ = y₂ ∧ y₂ = y₃))) ∧
    ((A * B + c ^ 2) * (2 * c ^ 2) - (2 * c ^ 2) * (2 * c ^ 2) = 2 * c ^ 2 * (A * B - c ^ 2)) := by
  have clos : ∀ y₁ y₂ y₃ : Bool, H y₁ y₂ y₃ false + H y₁ y₂ y₃ true =
      if (y₁ = y₂ ∧ y₂ = y₃) then A * B + c ^ 2 else 2 * c ^ 2 := by
    intro y₁ y₂ y₃
    rw [hH, hH]
    cases y₁ <;> cases y₂ <;> cases y₃ <;> simp <;> ring
  refine ⟨clos, ?_, by ring⟩
  intro hAB y₁ y₂ y₃
  rw [clos]
  have hc2 : (2 : ℂ) * c ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  by_cases h : y₁ = y₂ ∧ y₂ = y₃
  · rw [if_pos h, hAB]; simp [h]
  · rw [if_neg h]; simp [h, hc2]
