-- Prove2me | solution 1 for QDeformedDiscreteRicci.hermitian_spectral_gap_chasm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:14:24.662329+00:00
-- url     : https://prove2.me/submissions/a73cc2b2-c1a5-4d44-886d-77920c0414f2

import Theorems.hex_5f.hex_4b.Thm_QDeformedDiscreteRicci_dbip_grassmann_dp_pos
import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg

open QDeformedDiscreteRicci

theorem solution (q Q : Int) (hq : 2 ≤ q) (hQ : q * q ≤ Q) :
    2 ≤ Q * (q - 1) - q := by
  have hq2 : 4 ≤ q * q := (dbip_grassmann_dp_pos q hq).1
  have hQ4 : 4 ≤ Q := by omega
  have h1 : Q * (q - 1) - q = (Q - 2) * (q - 1) + (q - 2) := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_one]; omega
  rw [h1]
  have h2 : 2 ≤ (Q - 2) * (q - 1) := by
    have h := int_mul_nonneg (show 0 ≤ Q - 4 by omega) (show 0 ≤ q - 1 by omega)
    rw [Int.sub_mul] at h
    omega
  omega
