-- Prove2me | solution 1 for DistanceMatrixSNFCore.odd_cycle_four_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:48:27.798028+00:00
-- url     : https://prove2.me/submissions/2d4f0dd5-a2cc-4945-b165-2277e7cda19b

import Theorems.hex_8b.hex_c3.Thm_DistanceMatrixSNFCore_odd_cycle_bezout_sq

open DistanceMatrixSNFCore

theorem solution (r : Nat) :
    Nat.gcd 4 (2 * r + 1) = 1 := by
  have hdiv : Nat.gcd 4 (2 * r + 1) ∣ 1 := by
    have hd1 : Nat.gcd 4 (2 * r + 1) ∣ 4 * (r * (r + 1)) :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right 4 _)
    have hd2 : Nat.gcd 4 (2 * r + 1) ∣ (2 * r + 1) * (2 * r + 1) :=
      Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right _ _)
    rw [← odd_cycle_bezout_sq r] at hd2
    exact (Nat.dvd_add_right hd1).mp hd2
  exact Nat.eq_one_of_dvd_one hdiv
