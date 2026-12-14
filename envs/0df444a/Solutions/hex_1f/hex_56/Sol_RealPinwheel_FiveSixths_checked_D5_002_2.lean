-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D5_002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.472808+00:00
-- url     : https://prove2.me/submissions/5a11df30-920e-4f9c-9bc2-af01cfe32349

import Definitions.hex_be.hex_0a.Def_RealPinwheel_FiveSixths_WitnessD5_002
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 61, witnessCheck (witnessD5_002 j) = true ∧ (witnessD5_002 j).length ≤ 32 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
