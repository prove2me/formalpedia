-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_P9_319
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:17.907488+00:00
-- url     : https://prove2.me/submissions/590f0c3d-0642-42f9-8585-81f9a5890662

import Definitions.hex_b0.hex_ce.Def_RealPinwheel_FiveSixths_WitnessP9_319
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 68, witnessCheck (witnessP9_319 j) = true ∧ (witnessP9_319 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
