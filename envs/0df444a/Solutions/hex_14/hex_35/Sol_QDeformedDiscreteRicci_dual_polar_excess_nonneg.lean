-- Prove2me | solution 1 for QDeformedDiscreteRicci.dual_polar_excess_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:11:05.019112+00:00
-- url     : https://prove2.me/submissions/dfd49aaa-bda8-4e77-beaa-bbcbe7e5469a

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg
import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (q K F : Int) (hq : 1 ≤ q) (hK : 2 ≤ K) (hF : 1 ≤ F) :
    0 ≤ F * K * (q - 1) ∧ 0 < F * (K * (q - 1) + 2) := by
  have h1 : 0 ≤ K * (q - 1) := int_mul_nonneg (by omega) (by omega)
  constructor
  · exact int_mul_nonneg (int_mul_nonneg (by omega) (by omega)) (by omega)
  · exact int_mul_pos (by omega) (by omega)
