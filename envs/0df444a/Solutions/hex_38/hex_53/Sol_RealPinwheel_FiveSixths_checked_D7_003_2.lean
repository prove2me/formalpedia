-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.582731+00:00
-- url     : https://prove2.me/submissions/b4497a6b-a030-464b-a585-f3c674e34a03

import Definitions.hex_b8.hex_62.Def_RealPinwheel_FiveSixths_WitnessD7_003
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD7_003 j) = true ∧ (witnessD7_003 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
