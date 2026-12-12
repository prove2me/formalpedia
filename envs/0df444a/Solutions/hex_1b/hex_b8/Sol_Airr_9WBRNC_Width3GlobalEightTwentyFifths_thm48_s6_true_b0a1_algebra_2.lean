-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm48_s6_true_b0a1_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:20:44.217058+00:00
-- url     : https://prove2.me/submissions/5ab8e874-9b38-4895-9807-81c4f92aac02

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (q z y v1 qbc t : Int) :
    (1 - q) * (y + v1 + qbc + 2 * t) + (1 - q) * (qbc + t) + (q - (1 - q) * z) * y
    = y + (1 - q) * (v1 + 2 * qbc - z * y + 3 * t) := by
  have h1 : (q - (1 - q) * z) * y = q * y - (1 - q) * (z * y) := by
    rw [Int.sub_mul, Int.mul_assoc]
  have h2 : (1 - q) * (y + v1 + qbc + 2 * t) + (1 - q) * (qbc + t)
      = (1 - q) * (y + v1 + 2 * qbc + 3 * t) := by
    rw [← Int.mul_add]; congr 1; omega
  have h3 : (1 - q) * (y + v1 + 2 * qbc + 3 * t)
      = (1 - q) * y + (1 - q) * (v1 + 2 * qbc + 3 * t) := by
    rw [← Int.mul_add]; congr 1; omega
  have h4 : (1 - q) * (v1 + 2 * qbc - z * y + 3 * t)
      = (1 - q) * (v1 + 2 * qbc + 3 * t) - (1 - q) * (z * y) := by
    rw [← Int.mul_sub]; congr 1; omega
  have h5 : (1 - q) * y + q * y = y := by
    rw [← Int.add_mul, show (1 - q) + q = 1 by omega, Int.one_mul]
  rw [h2, h3, h1, h4]; omega
