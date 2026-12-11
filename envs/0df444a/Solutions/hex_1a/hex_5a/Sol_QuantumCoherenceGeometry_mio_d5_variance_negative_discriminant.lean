-- Prove2me | solution 1 for QuantumCoherenceGeometry.mio_d5_variance_negative_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:24:03.405718+00:00
-- url     : https://prove2.me/submissions/7d65577e-8036-4cae-a0c9-54805256dbef

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int
import Theorems.hex_e9.hex_a2.Thm_QuantumCoherenceGeometry_sq_nonneg_int

open QuantumCoherenceGeometry

theorem solution (x z : Int) (hz : 0 < z) :
    96 * (600 * (x * x) - 85 * x * z + 4 * (z * z))
      = (240 * x - 17 * z) * (240 * x - 17 * z) + 95 * (z * z) ∧
    0 < 600 * (x * x) - 85 * x * z + 4 * (z * z) := by
  have hid : 96 * (600 * (x * x) - 85 * x * z + 4 * (z * z))
      = (240 * x - 17 * z) * (240 * x - 17 * z) + 95 * (z * z) := by grind
  have hs1 : 0 ≤ (240 * x - 17 * z) * (240 * x - 17 * z) := sq_nonneg_int (240 * x - 17 * z)
  have hs2 : 0 < z * z := mul_pos_int hz hz
  exact ⟨hid, by omega⟩
