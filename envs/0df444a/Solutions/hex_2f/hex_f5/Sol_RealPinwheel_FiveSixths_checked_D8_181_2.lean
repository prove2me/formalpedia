-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_181
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.517697+00:00
-- url     : https://prove2.me/submissions/15337de5-9f7d-4f72-923f-18df73c0b428

import Definitions.hex_e8.hex_db.Def_RealPinwheel_FiveSixths_WitnessD8_181
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD8_181 j) = true ∧ (witnessD8_181 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
