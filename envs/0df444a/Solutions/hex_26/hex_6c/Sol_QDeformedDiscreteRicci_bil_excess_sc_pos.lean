-- Prove2me | solution 1 for QDeformedDiscreteRicci.bil_excess_sc_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:09:24.13377+00:00
-- url     : https://prove2.me/submissions/14c5b9e8-9ac3-4624-bd6b-fcde58b9d0b7

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg
import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (q D E : Int) (hq : 2 ≤ q) (hD : q * q ≤ D) (hE : q * q ≤ E) :
    0 < D * E * (q + 2) - q * (D + E + 1) := by
  have hD4 : 4 ≤ D := by
    have : 4 ≤ q * q := nlinarith_fallback_q hq
    omega
  have hE4 : 4 ≤ E := by
    have : 4 ≤ q * q := nlinarith_fallback_q hq
    omega
  -- Write D*E*(q+2) - q*(D+E+1) = (D - 1)*(E - 1)*q + 2*D*E - 2*q
  have hEq :
      D * E * (q + 2) - q * (D + E + 1)
      = (D - 1) * (E - 1) * q + 2 * (D * E - q) := by
    have a1 : D * E * (q + 2) = D * E * q + 2 * (D * E) := by
      rw [Int.mul_add, Int.mul_comm (D * E) 2]
    have a2 : (D - 1) * (E - 1) * q = D * E * q - D * q - E * q + q := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.one_mul]
      omega
    have a3 : q * (D + E + 1) = D * q + E * q + q := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_comm q D, Int.mul_comm q E]
    omega
  rw [hEq]
  have t1 : 0 < (D - 1) * (E - 1) * q :=
    int_mul_pos (int_mul_pos (by omega) (by omega)) (by omega)
  have hqq : q ≤ q * q := by
    have := int_mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ q - 1 by omega)
    rw [Int.mul_sub, Int.mul_one] at this; omega
  have hDE : q < D * E := by
    have hqD : q ≤ D := by omega
    have := int_mul_pos (show 0 < D by omega) (show 0 < E - 1 by omega)
    rw [Int.mul_sub, Int.mul_one] at this; omega
  omega
where
  nlinarith_fallback_q {q : Int} (hq : 2 ≤ q) : 4 ≤ q * q := by
    have h := int_mul_nonneg (show 0 ≤ q - 2 by omega) (show 0 ≤ q + 2 by omega)
    rw [Int.sub_mul, Int.mul_add, Int.mul_add] at h
    have h2 : 2 * q = q * 2 := Int.mul_comm 2 q
    omega
