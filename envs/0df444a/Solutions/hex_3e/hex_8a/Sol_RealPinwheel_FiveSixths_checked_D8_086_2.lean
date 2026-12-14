-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_086
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.218188+00:00
-- url     : https://prove2.me/submissions/c48bd8c8-50f6-49a9-a194-a9a9d86ee6f9

import Definitions.hex_cd.hex_75.Def_RealPinwheel_FiveSixths_WitnessD8_086
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_086 j) = true ∧ (witnessD8_086 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
