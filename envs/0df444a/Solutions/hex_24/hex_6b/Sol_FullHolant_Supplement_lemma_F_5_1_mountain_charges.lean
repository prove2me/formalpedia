-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_5_1_mountain_charges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:00:32.361833+00:00
-- url     : https://prove2.me/submissions/d33d3d63-8f8e-4278-b066-c7274dcdfa35

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open Finset

theorem solution :
    ∀ (d : ℕ) (x : Fin (2 * d) → Bool),
      ((((univ.filter fun i => x i = true).card : ℤ) - d = -d) ↔ x = fun _ => false) ∧
      ((((univ.filter fun i => x i = true).card : ℤ) - d = d) ↔ x = fun _ => true) ∧
      ((((univ.filter fun i => x i = true).card : ℤ) - d = -d ∨
          ((univ.filter fun i => x i = true).card : ℤ) - d = 0 ∨
          ((univ.filter fun i => x i = true).card : ℤ) - d = d) ↔
        (2 * (univ.filter fun i => x i = true).card = 2 * d ∨
          x = (fun _ => false) ∨ x = (fun _ => true))) := by
  intro d x
  have h0 : (univ.filter fun i => x i = true).card = 0 ↔ x = fun _ => false := by
    rw [card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro h; funext i; simpa using h (mem_univ i)
    · intro h i _; simp [h]
  have h1 : (univ.filter fun i => x i = true).card = 2 * d ↔ x = fun _ => true := by
    have hc : (univ : Finset (Fin (2 * d))).card = 2 * d := by simp
    rw [show (univ.filter fun i => x i = true).card = 2 * d ↔
        (univ.filter fun i => x i = true).card = (univ : Finset (Fin (2 * d))).card by rw [hc],
      card_univ, card_eq_iff_eq_univ, filter_eq_self]
    constructor
    · intro h; funext i; exact h i (mem_univ i)
    · intro h i _; simp [h]
  have A : (((univ.filter fun i => x i = true).card : ℤ) - d = -d) ↔ x = fun _ => false := by
    rw [← h0]; omega
  have B : (((univ.filter fun i => x i = true).card : ℤ) - d = d) ↔ x = fun _ => true := by
    rw [← h1]; omega
  refine ⟨A, B, ?_⟩
  rw [A, B]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · left; omega
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · right; left; omega
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
