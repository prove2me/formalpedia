-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_D8_047
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.871809+00:00
-- url     : https://prove2.me/submissions/be0cbc74-14ce-4f07-a1a1-e644b37cb155

import Definitions.hex_80.hex_cb.Def_RealPinwheel_FiveSixths_WitnessD8_047
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_047 j) = true ∧ (witnessD8_047 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
