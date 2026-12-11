-- Prove2me | solution 1 for MitoCristaeConfinementCert.abs_bound_of_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:39:27.525474+00:00
-- url     : https://prove2.me/submissions/7d85f64f-346b-4c05-90c6-e9c8b00bbec5

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (a b : Int) (hb : 0 <= b) (hsq : a * a <= b * b) :
    -b <= a /\ a <= b := by
  constructor
  · by_cases h : -b <= a
    · exact h
    · have hlt : b < -a := by omega
      have h1 : b * b <= (-a) * b := Int.mul_le_mul_of_nonneg_right (by omega) hb
      have h2 : (-a) * b < (-a) * (-a) := Int.mul_lt_mul_of_pos_left hlt (by omega)
      rw [Int.neg_mul_neg] at h2
      omega
  · by_cases h : a <= b
    · exact h
    · have hlt : b < a := by omega
      have h1 : b * b <= a * b := Int.mul_le_mul_of_nonneg_right (by omega) hb
      have h2 : a * b < a * a := Int.mul_lt_mul_of_pos_left hlt (by omega)
      omega
