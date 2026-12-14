-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_084
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.243558+00:00
-- url     : https://prove2.me/submissions/86b68904-59d9-4f3c-9d9d-edcb1f2728d3

import Definitions.hex_20.hex_79.Def_RealPinwheel_FiveSixths_WitnessD8_084
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_084 j) = true ∧ (witnessD8_084 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
