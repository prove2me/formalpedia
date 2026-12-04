-- Prove2me | solution 1 for LefebvreLemmas.nt_choose_two_mul_prime_modEq_two
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T07:44:33.714343+00:00
-- url     : https://prove2.me/submissions/17c8f200-9480-4d33-a4ac-851b7b4aa852

import Mathlib

set_option autoImplicit false

theorem solution (p : ℕ) (hp : p.Prime) : (2 * p).choose p ≡ 2 [MOD p ^ 2] := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have hs := Nat.sum_range_choose_sq (q + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hs
  have hd : (q + 1) ^ 2 ∣ ∑ i ∈ Finset.range q, ((q + 1).choose (i + 1)) ^ 2 := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_range] at hi
    exact pow_dvd_pow_of_dvd (hp.dvd_choose_self (by omega) (by omega)) 2
  obtain ⟨t, ht⟩ := hd
  rw [← hs, ht]
  simp only [Nat.choose_self, Nat.choose_zero_right, one_pow]
  unfold Nat.ModEq
  rw [add_assoc, Nat.mul_add_mod]
  rfl
