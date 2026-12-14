-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_012
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.29288+00:00
-- url     : https://prove2.me/submissions/b9475df4-fe88-4351-9572-29ec20786f8e

import Definitions.hex_ef.hex_3f.Def_RealPinwheel_FiveSixths_WitnessD6_012
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 43, witnessCheck (witnessD6_012 j) = true ∧ (witnessD6_012 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
