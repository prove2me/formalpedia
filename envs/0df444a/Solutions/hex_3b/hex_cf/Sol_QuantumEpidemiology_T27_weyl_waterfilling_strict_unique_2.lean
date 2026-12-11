-- Prove2me | solution 2 for QuantumEpidemiology.T27_weyl_waterfilling_strict_unique
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:27:29.479296+00:00
-- url     : https://prove2.me/submissions/8a2d0e9e-369d-4552-aac6-5202a6224493

import Theorems.hex_72.hex_12.Thm_QuantumEpidemiology_mul_nonneg_int
import Theorems.hex_4a.hex_ba.Thm_QuantumEpidemiology_mul_pos_int

open QuantumEpidemiology

theorem solution (a1 a2 u1 u2 : Int)
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (b1 : a1 < u1) (b2 : a2 ≤ u2) :
    a1 * a1 + a2 * a2 < u1 * u1 + u2 * u2 := by
  have s1 : a1 * a1 < u1 * u1 := by
    have hd : u1 * u1 - a1 * a1 = (u1 - a1) * (u1 + a1) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u1 a1]; omega
    have hpos := mul_pos_int (by omega : 0 < u1 - a1) (by omega : 0 < u1 + a1); omega
  have s2 : a2 * a2 ≤ u2 * u2 := by
    have hd : u2 * u2 - a2 * a2 = (u2 - a2) * (u2 + a2) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u2 a2]; omega
    have hnn := mul_nonneg_int (by omega : 0 ≤ u2 - a2) (by omega : 0 ≤ u2 + a2); omega
  omega
