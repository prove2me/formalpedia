-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_third_pairing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:08:36.528277+00:00
-- url     : https://prove2.me/submissions/a7ee0bf7-af9a-4a96-b180-9ccb9f7f1be6

import Mathlib

set_option autoImplicit false

theorem solution :
    ∀ a b c d : Bool,
      (∃ x₀ x₁ x₂ x₃ : Bool, ((x₀ ^^ x₁) = a ∧ (x₂ ^^ x₃) = b) ∧
        ((x₀ ^^ x₂) = c ∧ (x₁ ^^ x₃) = d)) →
      ∃ e f : Bool, ∀ x₀ x₁ x₂ x₃ : Bool,
        ((((x₀ ^^ x₁) = a ∧ (x₂ ^^ x₃) = b) ∧ ¬((x₀ ^^ x₂) = c ∧ (x₁ ^^ x₃) = d)) ∨
          (((x₀ ^^ x₂) = c ∧ (x₁ ^^ x₃) = d) ∧ ¬((x₀ ^^ x₁) = a ∧ (x₂ ^^ x₃) = b))) ↔
          ((x₀ ^^ x₃) = e ∧ (x₁ ^^ x₂) = f) := by
  decide
