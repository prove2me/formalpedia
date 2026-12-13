-- Prove2me | solution 1 for ABC.erdos_woods_two_conditions_fail
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T09:21:46.697971+00:00
-- url     : https://prove2.me/submissions/89d1ad2d-9244-4b2d-b28c-0822255a3e0d

import Mathlib

set_option autoImplicit false

private lemma prime_dvd_prime_pow_iff {p b : ℕ} (hp : Nat.Prime p)
    {k : ℕ} (hk : 1 ≤ k) : (p ∣ b ↔ p ∣ b ^ k) := by
  constructor
  · intro h
    exact h.trans (dvd_pow_self b (by omega))
  · intro h
    exact hp.dvd_of_dvd_pow h

theorem solution :
    ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
      ∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ a + d + (i : ℕ)) := by
  refine ⟨2, 6, by norm_num, by norm_num, ?_⟩
  intro i p hp
  fin_cases i
  · show p ∣ (2 : ℕ) ↔ p ∣ (8 : ℕ)
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact prime_dvd_prime_pow_iff hp (by norm_num)
  · show p ∣ (3 : ℕ) ↔ p ∣ (9 : ℕ)
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
    exact prime_dvd_prime_pow_iff hp (by norm_num)
