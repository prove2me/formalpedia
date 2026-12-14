-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_244
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.666691+00:00
-- url     : https://prove2.me/submissions/22117113-c875-44c1-8ab4-0b36c779a590

import Definitions.hex_c9.hex_64.Def_RealPinwheel_FiveSixths_WitnessD8_244
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 44, witnessCheck (witnessD8_244 j) = true ∧ (witnessD8_244 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
