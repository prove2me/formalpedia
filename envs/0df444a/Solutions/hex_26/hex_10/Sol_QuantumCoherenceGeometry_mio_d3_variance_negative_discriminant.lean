-- Prove2me | solution 1 for QuantumCoherenceGeometry.mio_d3_variance_negative_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:23:46.823571+00:00
-- url     : https://prove2.me/submissions/7d766e1c-40a4-4782-af23-f5abf4ac0f72

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int
import Theorems.hex_e9.hex_a2.Thm_QuantumCoherenceGeometry_sq_nonneg_int

open QuantumCoherenceGeometry

theorem solution (x z : Int) (hz : 0 < z) :
    32 * (72 * (x * x) - 15 * x * z + 2 * (z * z))
      = (48 * x - 5 * z) * (48 * x - 5 * z) + 39 * (z * z) ∧
    0 < 72 * (x * x) - 15 * x * z + 2 * (z * z) := by
  have hid : 32 * (72 * (x * x) - 15 * x * z + 2 * (z * z))
      = (48 * x - 5 * z) * (48 * x - 5 * z) + 39 * (z * z) := by grind
  have hs1 : 0 ≤ (48 * x - 5 * z) * (48 * x - 5 * z) := sq_nonneg_int (48 * x - 5 * z)
  have hs2 : 0 < z * z := mul_pos_int hz hz
  exact ⟨hid, by omega⟩
