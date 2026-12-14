-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_017
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.565788+00:00
-- url     : https://prove2.me/submissions/fd88a048-7332-47eb-ba3b-93bea332a52f

import Definitions.hex_ac.hex_ff.Def_RealPinwheel_FiveSixths_WitnessD6_017
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 36, witnessCheck (witnessD6_017 j) = true ∧ (witnessD6_017 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
