-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_020
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.840252+00:00
-- url     : https://prove2.me/submissions/d5e05732-bdde-419c-be37-8638bf92d7a7

import Definitions.hex_d8.hex_c5.Def_RealPinwheel_FiveSixths_WitnessD7_020
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD7_020 j) = true ∧ (witnessD7_020 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
