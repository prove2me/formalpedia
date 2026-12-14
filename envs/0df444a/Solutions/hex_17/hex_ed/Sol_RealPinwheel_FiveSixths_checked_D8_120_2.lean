-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_120
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:49.075484+00:00
-- url     : https://prove2.me/submissions/2ba76a16-576b-47dd-960b-d7ae529db592

import Definitions.hex_1c.hex_ab.Def_RealPinwheel_FiveSixths_WitnessD8_120
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_120 j) = true ∧ (witnessD8_120 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
