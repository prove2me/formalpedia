-- Prove2me | solution 1 for Airr_911T00.hyp_path_n4_th1_gt2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:48:11.057526+00:00
-- url     : https://prove2.me/submissions/1704d879-1697-45aa-8b2a-18edb31211eb

import Theorems.hex_04.hex_a0.Thm_Airr_911T00_pow2_ge_4d

open Airr_911T00

theorem solution (d : Nat) (hd : 5 ≤ d) :
    2 * (d * d - 2 * d - 4) < 2 ^ (d + 1) * (d - 4) := by
  by_cases hd5 : d = 5
  · subst hd5; decide
  · by_cases hd6 : d = 6
    · subst hd6; decide
    · have hd7 : 7 ≤ d := by omega
      have hpow : 4 * d ≤ 2 ^ d := pow2_ge_4d d (by omega)
      have hpow1 : 8 * d ≤ 2 ^ (d + 1) := by
        have hp : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
        omega
      have hlin : 2 * d ≤ 8 * (d - 4) := by omega
      have hm1 : 2 * (d * d) = d * (2 * d) := Nat.mul_left_comm 2 d d
      have hm2 : d * (2 * d) ≤ d * (8 * (d - 4)) := Nat.mul_le_mul_left d hlin
      have hm3 : d * (8 * (d - 4)) = (8 * d) * (d - 4) := by
        rw [← Nat.mul_assoc d 8 (d - 4), Nat.mul_comm d 8]
      have hm4 : (8 * d) * (d - 4) ≤ 2 ^ (d + 1) * (d - 4) := Nat.mul_le_mul_right (d - 4) hpow1
      have hpos : 2 * d + 4 ≤ d * d := by
        have hdd : 7 * d ≤ d * d := Nat.mul_le_mul_right d hd7
        omega
      omega
