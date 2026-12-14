-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_059
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.886691+00:00
-- url     : https://prove2.me/submissions/4c42be10-cbd5-4466-8a2c-7cfa5d1a324d

import Definitions.hex_31.hex_39.Def_RealPinwheel_FiveSixths_WitnessD7_059
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 32, witnessCheck (witnessD7_059 j) = true ∧ (witnessD7_059 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
