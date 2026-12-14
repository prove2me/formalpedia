-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_005
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.79849+00:00
-- url     : https://prove2.me/submissions/d661d3e4-5bcb-40d0-9417-9d36522e2df5

import Definitions.hex_42.hex_5f.Def_RealPinwheel_FiveSixths_WitnessD6_005
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD6_005 j) = true ∧ (witnessD6_005 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
