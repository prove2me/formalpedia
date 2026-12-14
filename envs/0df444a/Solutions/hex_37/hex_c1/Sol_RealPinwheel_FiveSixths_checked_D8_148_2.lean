-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_148
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.935489+00:00
-- url     : https://prove2.me/submissions/0c51a832-83e9-4dbc-a93d-d4a53dfe42ca

import Definitions.hex_69.hex_6d.Def_RealPinwheel_FiveSixths_WitnessD8_148
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_148 j) = true ∧ (witnessD8_148 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
