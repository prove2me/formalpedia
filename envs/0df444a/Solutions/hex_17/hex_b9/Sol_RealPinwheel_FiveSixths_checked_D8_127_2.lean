-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_127
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.925131+00:00
-- url     : https://prove2.me/submissions/435e19e5-9161-4a7f-b299-72f5a4a6391c

import Definitions.hex_bd.hex_68.Def_RealPinwheel_FiveSixths_WitnessD8_127
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_127 j) = true ∧ (witnessD8_127 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
