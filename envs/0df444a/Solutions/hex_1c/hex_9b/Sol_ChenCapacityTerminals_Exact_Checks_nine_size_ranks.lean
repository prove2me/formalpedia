-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Checks.nine_size_ranks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:42:09.369431+00:00
-- url     : https://prove2.me/submissions/50b402e4-5260-4ae7-aca6-b8c3e3f7f4a5

import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

open Finset

theorem solution :
    -- a child with at most half of its parent's vertices has strictly smaller size rank ⌊log₂ s⌋ ...
    (∀ s n : ℕ, 1 ≤ s → 2 * s ≤ n → Nat.log 2 s < Nat.log 2 n) ∧
    -- ... and in a 686-vertex input the non-heavy children (1 ≤ s ≤ 343) take exactly nine ranks
    (Icc 1 (686 / 2)).image (Nat.log 2) = range 9 ∧
    ((Icc 1 (686 / 2)).image (Nat.log 2)).card = 9 := by
  have hrank : ∀ s n : ℕ, 1 ≤ s → 2 * s ≤ n → Nat.log 2 s < Nat.log 2 n := by
    intro s n hs hn
    have h1 : Nat.log 2 (s * 2) = Nat.log 2 s + 1 := Nat.log_mul_base (by norm_num) (by omega)
    have h2 : Nat.log 2 (s * 2) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    omega
  have himg : (Icc 1 (686 / 2)).image (Nat.log 2) = range 9 := by
    ext k
    simp only [mem_image, mem_Icc, mem_range]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      exact Nat.log_lt_of_lt_pow (by omega) (by norm_num at hs2 ⊢; omega)
    · intro hk
      refine ⟨2 ^ k, ⟨Nat.one_le_two_pow, ?_⟩, Nat.log_pow (by norm_num) k⟩
      have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this ⊢
      omega
  exact ⟨hrank, himg, by rw [himg, card_range]⟩
