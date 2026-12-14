-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_213
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:01.28573+00:00
-- url     : https://prove2.me/submissions/06734641-0988-4700-8942-f24afcbbb35c

import Definitions.hex_a7.hex_ed.Def_RealPinwheel_FiveSixths_WitnessD8_213
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 26, witnessCheck (witnessD8_213 j) = true ∧ (witnessD8_213 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
