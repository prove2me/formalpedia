-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.three_var_amgm_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:24:39.244832+00:00
-- url     : https://prove2.me/submissions/16e60c9f-a63a-4a8a-990e-715aba09145c

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X
import Theorems.hex_7e.hex_bb.Thm_MitoTwoBandCubicHopfieldCert_int_sq_nonneg

open MitoTwoBandCubicHopfieldCert

theorem solution (a b c : Int) (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) :
    9 * (a * b * c) <= (a + b + c) * (a * b + b * c + c * a) := by
  have h1 : 0 <= a * ((b - c) * (b - c)) := Int.mul_nonneg ha (int_sq_nonneg (b - c))
  have h2 : 0 <= b * ((c - a) * (c - a)) := Int.mul_nonneg hb (int_sq_nonneg (c - a))
  have h3 : 0 <= c * ((a - b) * (a - b)) := Int.mul_nonneg hc (int_sq_nonneg (a - b))
  have hid :
      (a + b + c) * (a * b + b * c + c * a) - 9 * (a * b * c) =
      a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) + c * ((a - b) * (a - b)) := by
    have eL :
        (a + b + c) * (a * b + b * c + c * a) =
        a * (a * b) + a * (b * c) + a * (c * a) +
        b * (a * b) + b * (b * c) + b * (c * a) +
        c * (a * b) + c * (b * c) + c * (c * a) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      omega
    have e1 : a * ((b - c) * (b - c)) = a * (b * b) - 2 * (a * b * c) + a * (c * c) := by
      have s : (b - c) * (b - c) = b * b - 2 * (b * c) + c * c := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c b]
        omega
      rw [s, Int.mul_add, Int.mul_sub]
      have h2m : a * (2 * (b * c)) = 2 * (a * b * c) := by ac_rfl
      omega
    have e2 : b * ((c - a) * (c - a)) = b * (c * c) - 2 * (a * b * c) + b * (a * a) := by
      have s : (c - a) * (c - a) = c * c - 2 * (c * a) + a * a := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a c]
        omega
      rw [s, Int.mul_add, Int.mul_sub]
      have h2m : b * (2 * (c * a)) = 2 * (a * b * c) := by ac_rfl
      omega
    have e3 : c * ((a - b) * (a - b)) = c * (a * a) - 2 * (a * b * c) + c * (b * b) := by
      have s : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
        omega
      rw [s, Int.mul_add, Int.mul_sub]
      have h2m : c * (2 * (a * b)) = 2 * (a * b * c) := by ac_rfl
      omega
    have m1 : a * (a * b) = b * (a * a) := by ac_rfl
    have m2 : a * (c * a) = c * (a * a) := by ac_rfl
    have m3 : b * (a * b) = a * (b * b) := by ac_rfl
    have m4 : b * (b * c) = c * (b * b) := by ac_rfl
    have m5 : c * (b * c) = b * (c * c) := by ac_rfl
    have m6 : c * (c * a) = a * (c * c) := by ac_rfl
    have m7 : a * (b * c) = a * b * c := by ac_rfl
    have m8 : b * (c * a) = a * b * c := by ac_rfl
    have m9 : c * (a * b) = a * b * c := by ac_rfl
    rw [eL, e1, e2, e3, m1, m2, m3, m4, m5, m6, m7, m8, m9]
    omega
  omega
