-- Prove2me | solution 1 for QDeformedDiscreteRicci.bil_excess_rc_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:09:40.946975+00:00
-- url     : https://prove2.me/submissions/517c66ec-14aa-47a7-b5dc-ea9404033017

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg

open QDeformedDiscreteRicci

theorem solution (q D E : Int) (hq : 2 ≤ q) (hD : 4 ≤ D) (hE : 4 ≤ E) :
    0 < D * E * (q + 2) + (q - 2) * (D + E) - 3 * q + 2 := by
  have h1 : 0 ≤ (q - 2) * (D + E) := int_mul_nonneg (by omega) (by omega)
  have h2 : 16 ≤ D * E := by
    have h := int_mul_nonneg (show 0 ≤ D - 4 by omega) (show 0 ≤ E - 4 by omega)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
    have c1 : 4 * E = E * 4 := Int.mul_comm 4 E
    omega
  have h3 : 16 * (q + 2) ≤ D * E * (q + 2) := by
    have h := int_mul_nonneg (show 0 ≤ D * E - 16 by omega) (show 0 ≤ q + 2 by omega)
    rw [Int.sub_mul] at h
    omega
  omega
