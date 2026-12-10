-- Prove2me | solution 4 for twin_prime_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T01:42:24.014888+00:00
-- url     : https://prove2.me/submissions/47bc3e13-7c13-4f78-b0b7-b19ab748ce20
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_33.hex_20.Thm_seed_twin_bb_h1
import Theorems.hex_1d.hex_b0.Thm_seed_twin_bb_h2

theorem solution : {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}.Infinite := by
  have h1 := seed_twin_bb_h1
  have h2 := seed_twin_bb_h2
  obtain ⟨C, _, hC⟩ := h2
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases h : ∃ p : Nat, M < p ∧ Nat.Prime p ∧ Nat.Prime (p+2)
  · obtain ⟨p, hp, hpp, hpq⟩ := h
    exact ⟨p, ⟨hpp, hpq⟩, hp⟩
  · obtain ⟨X, hX⟩ := h1 (C*(M+1)+C+1)
    have hsub : ((Finset.range X).filter (fun p =>
        decide (Nat.Prime p ∧ Nat.Prime (p+2)) = true)) ⊆
        Finset.range (M+1) := by
      intro p hp
      have hprime := decide_eq_true_eq.mp (Finset.mem_filter.mp hp).2
      apply Finset.mem_range.mpr
      by_contra hn
      exact h ⟨p, by omega, hprime.1, hprime.2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    have hm := Nat.mul_le_mul_left C hc
    have hb := hC X
    omega
