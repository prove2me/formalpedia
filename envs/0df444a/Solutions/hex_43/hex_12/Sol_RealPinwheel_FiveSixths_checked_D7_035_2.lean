-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_035
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.223988+00:00
-- url     : https://prove2.me/submissions/1faa06e0-dc4e-494c-b64a-e234bc73bf6a

import Definitions.hex_fa.hex_67.Def_RealPinwheel_FiveSixths_WitnessD7_035
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD7_035 j) = true ∧ (witnessD7_035 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
