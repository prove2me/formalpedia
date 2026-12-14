-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_012
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.588952+00:00
-- url     : https://prove2.me/submissions/3a366e3d-52ac-4a19-8df0-85d1032c1218

import Definitions.hex_75.hex_6a.Def_RealPinwheel_FiveSixths_WitnessD8_012
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 3, witnessCheck (witnessD8_012 j) = true ∧ (witnessD8_012 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
