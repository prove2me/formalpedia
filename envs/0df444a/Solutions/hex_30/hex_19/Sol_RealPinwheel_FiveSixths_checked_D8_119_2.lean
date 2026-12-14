-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_119
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:49.270959+00:00
-- url     : https://prove2.me/submissions/f538fcce-02ce-4163-9a95-63919b96b2cb

import Definitions.hex_12.hex_1a.Def_RealPinwheel_FiveSixths_WitnessD8_119
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_119 j) = true ∧ (witnessD8_119 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
