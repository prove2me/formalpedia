-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_042
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.754357+00:00
-- url     : https://prove2.me/submissions/d82aef5c-8c53-4379-8e41-066f91458bb7

import Definitions.hex_4f.hex_94.Def_RealPinwheel_FiveSixths_WitnessD7_042
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD7_042 j) = true ∧ (witnessD7_042 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
