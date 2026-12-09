-- Prove2me | solution 1 for QDeformedDiscreteRicci.grassmann_excess_h_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:10:09.074566+00:00
-- url     : https://prove2.me/submissions/4c8bd44b-50e0-49ce-a69b-e267ee31c467

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg
import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (q K M : Int) (hq : 1 ≤ q) (hK : 2 ≤ K) (hM : 2 ≤ M) :
    0 < K * q * (M * (q - 1) + 2) := by
  have h1 : 0 ≤ M * (q - 1) := int_mul_nonneg (by omega) (by omega)
  exact int_mul_pos (int_mul_pos (by omega) (by omega)) (by omega)
