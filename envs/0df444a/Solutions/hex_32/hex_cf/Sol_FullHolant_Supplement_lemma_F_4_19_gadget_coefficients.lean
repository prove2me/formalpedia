-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_4_19_gadget_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:00:11.269145+00:00
-- url     : https://prove2.me/submissions/9ede4966-4041-4c43-adfa-1cd7cafa60fe

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem solution :
    (∀ (n : ℕ) (x : Fin n → Bool), 3 ≤ n → ∃ i j : Fin n, i ≠ j ∧ x i = x j) ∧
    (∀ m w : ℕ, Even m → w ≤ m → ((-1 : ℂ) ^ (m - w) = (-1) ^ w)) ∧
    (∀ (m w : ℕ) (c₀ c₁ : ℂ), Even m → w ≤ m → c₀ ≠ 0 →
      (2 : ℂ) ^ m * (-1) ^ (m - w) * c₁ ^ 2 =
        ((2 : ℂ) ^ m * (-1) ^ w * c₀ ^ 2) * (c₁ / c₀) ^ 2) := by
  have sign : ∀ m w : ℕ, Even m → w ≤ m → ((-1 : ℂ) ^ (m - w) = (-1) ^ w) := by
    intro m w hm hw
    obtain ⟨k, rfl⟩ := hm
    have h : (-1 : ℂ) ^ (k + k - w) * (-1) ^ w = (-1) ^ w * (-1) ^ w := by
      rw [← pow_add, Nat.sub_add_cancel hw, ← pow_add, ← two_mul, ← two_mul, pow_mul, pow_mul]
      norm_num
    have hne : ((-1 : ℂ) ^ w) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_right_cancel₀ hne h
  refine ⟨?_, sign, ?_⟩
  · intro n x hn
    have : Fintype.card Bool < Fintype.card (Fin n) := by simp; omega
    obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt x this
    exact ⟨i, j, hij, h⟩
  · intro m w c₀ c₁ hm hw hc
    rw [sign m w hm hw]
    field_simp
