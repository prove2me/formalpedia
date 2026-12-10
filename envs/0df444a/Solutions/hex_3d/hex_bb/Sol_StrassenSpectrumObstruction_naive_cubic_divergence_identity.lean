-- Prove2me | solution 1 for StrassenSpectrumObstruction.naive_cubic_divergence_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:44:06.896611+00:00
-- url     : https://prove2.me/submissions/f6b56b30-cc98-4dca-8b86-454f0f0cb6b3

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution (m : Int) :
    (2 * m + 1) ^ 3 - 27 * m ^ 2 = (m - 1) ^ 2 * (8 * m + 1) ∧
    (2 ≤ m → 27 * m ^ 2 < (2 * m + 1) ^ 3) := by
  refine ⟨by grind, fun h => ?_⟩
  have h1 : 0 < m - 1 := by omega
  have h2 : 0 < (m - 1) ^ 2 := by rw [show (m-1)^2 = (m-1)*(m-1) by grind]; exact Int.mul_pos h1 h1
  have h3 : 0 < 8 * m + 1 := by omega
  have := Int.mul_pos h2 h3
  grind
