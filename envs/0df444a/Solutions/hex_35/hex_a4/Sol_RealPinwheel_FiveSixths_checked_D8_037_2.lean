-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_037
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.878486+00:00
-- url     : https://prove2.me/submissions/41230732-2a75-4387-9a93-fed39d31d43c

import Definitions.hex_5a.hex_53.Def_RealPinwheel_FiveSixths_WitnessD8_037
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_037 j) = true ∧ (witnessD8_037 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
