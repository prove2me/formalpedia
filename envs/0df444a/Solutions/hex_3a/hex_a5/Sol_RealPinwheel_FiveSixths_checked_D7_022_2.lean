-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_022
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.731551+00:00
-- url     : https://prove2.me/submissions/3230023d-2a6a-4c1c-a509-0c79885bd4e3

import Definitions.hex_5b.hex_96.Def_RealPinwheel_FiveSixths_WitnessD7_022
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD7_022 j) = true ∧ (witnessD7_022 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
