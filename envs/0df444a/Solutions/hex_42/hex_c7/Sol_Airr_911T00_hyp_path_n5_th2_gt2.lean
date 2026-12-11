-- Prove2me | solution 1 for Airr_911T00.hyp_path_n5_th2_gt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:49:01.127722+00:00
-- url     : https://prove2.me/submissions/65535e1f-d2fd-4682-aed5-f3fdc01c2323

import Theorems.hex_e5.hex_db.Thm_Airr_911T00_mul_le_mul_both
import Theorems.hex_04.hex_a0.Thm_Airr_911T00_pow2_ge_4d

open Airr_911T00

theorem solution (d : Nat) (hd : 2 ≤ d) :
    2 * ((d + 2) * (2 * d * d + 2 * d - 1)) < 2 ^ d * (4 * d * d + 6 * d - 3) := by
  by_cases hd2 : d = 2
  · subst hd2; decide
  · by_cases hd3 : d = 3
    · subst hd3; decide
    · by_cases hd4 : d = 4
      · subst hd4; decide
      · have hd5 : 5 ≤ d := by omega
        have hpow : 4 * d ≤ 2 ^ d := pow2_ge_4d d (by omega)
        have hm2 : 2 * (d * d) + 2 * d - 1 ≤ 4 * (d * d) + 6 * d - 3 := by
          have hdd : 2 * (d * d) ≤ 4 * (d * d) := Nat.mul_le_mul_right (d * d) (by omega)
          have h5 : 25 ≤ d * d := mul_le_mul_both hd5 hd5
          omega
        have hpow_r : (4 * d) * (4 * d * d + 6 * d - 3) ≤ 2 ^ d * (4 * d * d + 6 * d - 3) :=
          Nat.mul_le_mul_right _ hpow
        have hlhs : 2 * ((d + 2) * (2 * d * d + 2 * d - 1)) = (2 * d + 4) * (2 * d * d + 2 * d - 1) := by
          rw [← Nat.mul_assoc, Nat.mul_add]
        have hpos : 1 ≤ 2 * d * d + 2 * d - 1 := by
          have h5 : 25 ≤ d * d := mul_le_mul_both hd5 hd5
          rw [Nat.mul_assoc]; omega
        have hlt1 : (2 * d + 4) * (2 * d * d + 2 * d - 1) < (4 * d) * (2 * d * d + 2 * d - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hpos
        have hle2 : (4 * d) * (2 * d * d + 2 * d - 1) ≤ (4 * d) * (4 * d * d + 6 * d - 3) := by
          have hst1 : 2 * d * d + 2 * d - 1 = 2 * (d * d) + 2 * d - 1 := by rw [Nat.mul_assoc]
          have hst2 : 4 * d * d + 6 * d - 3 = 4 * (d * d) + 6 * d - 3 := by rw [Nat.mul_assoc]
          rw [hst1, hst2]
          exact Nat.mul_le_mul_left (4 * d) hm2
        omega
