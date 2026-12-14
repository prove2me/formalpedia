-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:11.08322+00:00
-- url     : https://prove2.me/submissions/ea46eb85-5da6-455a-b343-d6106561ca59

import Definitions.hex_04.hex_64.Def_RealPinwheel_FiveSixths_WitnessD7_000
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 3, witnessCheck (witnessD7_000 j) = true ∧ (witnessD7_000 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
