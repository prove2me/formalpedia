-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_153
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.792582+00:00
-- url     : https://prove2.me/submissions/0ec26817-2562-49a9-ae2c-fc9873dac6ee

import Definitions.hex_f7.hex_ad.Def_RealPinwheel_FiveSixths_WitnessD8_153
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_153 j) = true ∧ (witnessD8_153 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
