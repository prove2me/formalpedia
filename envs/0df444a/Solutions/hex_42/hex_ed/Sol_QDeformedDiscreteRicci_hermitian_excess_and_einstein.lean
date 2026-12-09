-- Prove2me | solution 1 for QDeformedDiscreteRicci.hermitian_excess_and_einstein
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:11:21.714608+00:00
-- url     : https://prove2.me/submissions/53923031-2dfb-4cef-8372-8dae6346051a

import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg

open QDeformedDiscreteRicci

theorem solution (q K : Int) (hq : 2 ≤ q) (hK : 2 ≤ K) :
    0 ≤ K * (q - 2) * (q + 1) ∧ K * (2 - 2) * (2 + 1) = 0 := by
  constructor
  · exact int_mul_nonneg (int_mul_nonneg (by omega) (by omega)) (by omega)
  · omega
