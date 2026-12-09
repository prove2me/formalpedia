-- Prove2me | solution 1 for QDeformedDiscreteRicci.dbip_bil_her_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:12:39.337901+00:00
-- url     : https://prove2.me/submissions/cc81bde7-f33a-4306-9282-eb962d833e20

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg

open QDeformedDiscreteRicci

theorem solution (q : Int) (hq : 2 ≤ q) :
    3 ≤ q * q - q + 1 ∧ 1 ≤ q * q - q - 1 := by
  have h := int_mul_nonneg (show 0 ≤ q - 2 by omega) (show 0 ≤ q + 1 by omega)
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one] at h
  have c : 2 * q = q * 2 := Int.mul_comm 2 q
  constructor
  · omega
  · omega
