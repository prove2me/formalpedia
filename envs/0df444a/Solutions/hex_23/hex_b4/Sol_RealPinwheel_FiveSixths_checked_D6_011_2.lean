-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_011
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.2826+00:00
-- url     : https://prove2.me/submissions/ab070726-c00d-4d45-bea4-b51a0a08330d

import Definitions.hex_3a.hex_d9.Def_RealPinwheel_FiveSixths_WitnessD6_011
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 39, witnessCheck (witnessD6_011 j) = true ∧ (witnessD6_011 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
