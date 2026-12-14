-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_103
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.550673+00:00
-- url     : https://prove2.me/submissions/734f3140-1e8c-4c3e-81ce-f7fb1b656317

import Definitions.hex_2a.hex_dd.Def_RealPinwheel_FiveSixths_WitnessD8_103
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_103 j) = true ∧ (witnessD8_103 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
