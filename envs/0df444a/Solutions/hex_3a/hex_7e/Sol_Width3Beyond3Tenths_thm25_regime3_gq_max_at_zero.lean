-- Prove2me | solution 1 for Width3Beyond3Tenths.thm25_regime3_gq_max_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:26:32.061048+00:00
-- url     : https://prove2.me/submissions/7e1e3510-ebc8-4755-ab48-c905bae3c3f2

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Theorems.hex_15.hex_96.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_left
import Theorems.hex_34.hex_69.Thm_Width3Beyond3Tenths_int_mul_le_mul_nonneg_right
import Theorems.hex_28.hex_57.Thm_Width3Beyond3Tenths_mul_scale_const

open Width3Beyond3Tenths

theorem solution
    (S d q : Int)
    (hS : 0 < S) (hq0 : 0 ≤ q) (hqd : q ≤ d) (hd : 10000 * d ≤ 3045 * S) :
    d * S * (S - q) ≤ (S - d) * (S + d) * (S + d - q) := by
  have h1 : S - q ≤ S + d - q := by omega
  have h2 : d * S ≤ (S - d) * (S + d) := by
    have hsq1 : (10000 * d) * (10000 * d) ≤ (3045 * S) * (3045 * S) := by
      have h1a := int_mul_le_mul_nonneg_left (by omega : 0 ≤ 10000 * d) hd
      have h1b := int_mul_le_mul_nonneg_right (by omega : 0 ≤ 3045 * S) hd
      exact Int.le_trans h1a h1b
    rw [mul_scale_const 10000 10000 d d, mul_scale_const 3045 3045 S S] at hsq1
    have h3 : (S - d) * (S + d) = S * S - d * d := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm d S]; omega
    have h5 : 10000 * (d * S) ≤ 3045 * (S * S) := by
      have := int_mul_le_mul_nonneg_right (by omega : 0 ≤ S) hd
      rw [Int.mul_assoc, Int.mul_assoc] at this
      exact this
    have hSS : 0 < S * S := Int.mul_pos hS hS
    have hdd : 0 ≤ d * d := Int.mul_nonneg (by omega) (by omega)
    omega
  have h3 := int_mul_le_mul_nonneg_right (by omega : 0 ≤ S - q) h2
  have h4 := int_mul_le_mul_nonneg_left (by
    have : 0 ≤ d * S := Int.mul_nonneg (by omega) (by omega)
    omega : 0 ≤ (S - d) * (S + d)) h1
  exact Int.le_trans h3 h4
