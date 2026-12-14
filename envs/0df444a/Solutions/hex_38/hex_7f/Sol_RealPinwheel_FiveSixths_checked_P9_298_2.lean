-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_P9_298
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:18.480591+00:00
-- url     : https://prove2.me/submissions/59b91b5b-6be7-4c1b-85d8-a89457454205

import Definitions.hex_08.hex_c0.Def_RealPinwheel_FiveSixths_WitnessP9_298
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 50, witnessCheck (witnessP9_298 j) = true ∧ (witnessP9_298 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
