-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.469301+00:00
-- url     : https://prove2.me/submissions/e7f29a13-c92f-4d74-826b-1fe71c45b553

import Definitions.hex_d9.hex_4e.Def_RealPinwheel_FiveSixths_WitnessD8_006
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 2, witnessCheck (witnessD8_006 j) = true ∧ (witnessD8_006 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
