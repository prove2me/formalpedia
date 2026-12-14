-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_032
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.369649+00:00
-- url     : https://prove2.me/submissions/d112bbc0-70e9-4468-becb-ff0986b4697c

import Definitions.hex_82.hex_5c.Def_RealPinwheel_FiveSixths_WitnessD7_032
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD7_032 j) = true ∧ (witnessD7_032 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
