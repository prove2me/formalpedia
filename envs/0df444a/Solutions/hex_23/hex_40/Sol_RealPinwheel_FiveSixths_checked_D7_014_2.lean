-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_014
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.067949+00:00
-- url     : https://prove2.me/submissions/c40b9a59-4cef-4e14-9c8f-0a9d9c80f233

import Definitions.hex_cd.hex_71.Def_RealPinwheel_FiveSixths_WitnessD7_014
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD7_014 j) = true ∧ (witnessD7_014 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
