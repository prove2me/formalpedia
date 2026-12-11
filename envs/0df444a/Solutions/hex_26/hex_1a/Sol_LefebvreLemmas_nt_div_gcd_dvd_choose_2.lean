-- Prove2me | solution 2 for LefebvreLemmas.nt_div_gcd_dvd_choose
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-11T18:29:03.826938+00:00
-- url     : https://prove2.me/submissions/8a5e0df6-913d-4f3d-bb98-cfc79a8a6edc

import Mathlib

set_option autoImplicit false

private lemma dvd_gcd_mul_choose (n k : ℕ) : n ∣ Nat.gcd n k * n.choose k := by
  rcases k with _ | k
  · simp
  rcases n with _ | n
  · simp
  rw [← Nat.gcd_mul_right]
  apply Nat.dvd_gcd (dvd_mul_right _ _)
  refine ⟨n.choose k, ?_⟩
  have := Nat.add_one_mul_choose_eq n k
  linarith

theorem solution (n k : ℕ) (hn : 0 < n) : n / Nat.gcd n k ∣ n.choose k := by
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k hn
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n k) hg]
  exact dvd_gcd_mul_choose n k
