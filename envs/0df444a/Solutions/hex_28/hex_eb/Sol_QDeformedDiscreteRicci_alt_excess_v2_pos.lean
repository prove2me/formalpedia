-- Prove2me | solution 1 for QDeformedDiscreteRicci.alt_excess_v2_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:12:11.526297+00:00
-- url     : https://prove2.me/submissions/70663c6b-24a0-4ba4-83c0-b45f18fa114e

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg
import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (q Q : Int) (hq : 2 ≤ q) (hQ : 4 ≤ Q) :
    0 < (Q * q - 1) * (Q * (q * q) + 2 * Q + 2 * q - 1) := by
  have hQq : 8 ≤ Q * q := by
    have h := int_mul_nonneg (show 0 ≤ Q - 4 by omega) (show 0 ≤ q - 2 by omega)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h
    have c : 4 * q = q * 4 := Int.mul_comm 4 q
    omega
  have hQqq : 0 < Q * (q * q) := int_mul_pos (by omega) (int_mul_pos (by omega) (by omega))
  exact int_mul_pos (by omega) (by omega)
