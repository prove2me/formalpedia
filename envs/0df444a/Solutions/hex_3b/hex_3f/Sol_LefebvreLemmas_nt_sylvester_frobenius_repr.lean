-- Prove2me | solution 1 for LefebvreLemmas.nt_sylvester_frobenius_repr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:47:41.015805+00:00
-- url     : https://prove2.me/submissions/71b76aea-df13-4d83-a745-da1dcf51d7de

import Mathlib

set_option autoImplicit false
theorem solution (a b : ℕ) (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (hn : (a - 1) * (b - 1) ≤ n) : ∃ x y : ℕ, a * x + b * y = n := by
  obtain ⟨x, y, h⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a b n (by simp [hab.gcd_eq_one]) hn
  exact ⟨x, y, by simpa only [Nat.mul_comm] using h⟩
