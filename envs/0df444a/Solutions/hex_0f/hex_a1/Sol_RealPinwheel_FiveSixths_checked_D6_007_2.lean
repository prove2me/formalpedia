-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.637331+00:00
-- url     : https://prove2.me/submissions/483d0f94-9467-4ac2-864e-ffcc6d9f3ad6

import Definitions.hex_9d.hex_31.Def_RealPinwheel_FiveSixths_WitnessD6_007
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 30, witnessCheck (witnessD6_007 j) = true ∧ (witnessD6_007 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
