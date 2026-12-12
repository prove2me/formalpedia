-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm53_s5_1_H0_q_elimination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:21:56.973761+00:00
-- url     : https://prove2.me/submissions/62ed23b3-eec1-4723-90b9-54458b468db3

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (q d z y g1 uc r : Int)
    (hq_lo : (1 - q) * (z + uc) ≤ q) (hq_hi : q ≤ d)
    (hy : 0 ≤ y) (hcore : 0 ≤ y + 2 * g1 + 3 * r) :
    y + (1 - q) * (2 * g1 - z * y + 3 * r - uc * y)
      = (1 - q) * (y + 2 * g1 + 3 * r) + (q - (1 - q) * (z + uc)) * y ∧
    (1 - d) * (y + 2 * g1 + 3 * r) ≤ y + (1 - q) * (2 * g1 - z * y + 3 * r - uc * y) := by
  have hid : y + (1 - q) * (2 * g1 - z * y + 3 * r - uc * y)
      = (1 - q) * (y + 2 * g1 + 3 * r) + (q - (1 - q) * (z + uc)) * y := by
    have h1 : (1 - q) * (2 * g1 - z * y + 3 * r - uc * y)
        = (1 - q) * (2 * g1 + 3 * r) - (1 - q) * ((z + uc) * y) := by
      have ha : 2 * g1 - z * y + 3 * r - uc * y = (2 * g1 + 3 * r) - (z + uc) * y := by
        rw [Int.add_mul]; omega
      rw [ha, Int.mul_sub]
    have h2 : (1 - q) * (y + 2 * g1 + 3 * r)
        = (1 - q) * y + (1 - q) * (2 * g1 + 3 * r) := by
      have hb : y + 2 * g1 + 3 * r = y + (2 * g1 + 3 * r) := by omega
      rw [hb, Int.mul_add]
    have h3 : (q - (1 - q) * (z + uc)) * y = q * y - (1 - q) * ((z + uc) * y) := by
      rw [Int.sub_mul, Int.mul_assoc]
    have h4 : (1 - q) * y + q * y = y := by
      rw [← Int.add_mul, show (1 - q) + q = 1 by omega, Int.one_mul]
    rw [h1, h2, h3]; omega
  constructor
  · exact hid
  · rw [hid]
    have hA : (1 - d) * (y + 2 * g1 + 3 * r) ≤ (1 - q) * (y + 2 * g1 + 3 * r) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hcore
    have hB : 0 ≤ (q - (1 - q) * (z + uc)) * y :=
      Int.mul_nonneg (by omega) hy
    omega
