-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_001
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.786649+00:00
-- url     : https://prove2.me/submissions/fdf3d8e4-7ca3-4f27-a607-a6333f509267

import Definitions.hex_d6.hex_7f.Def_RealPinwheel_FiveSixths_WitnessD7_001
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD7_001 j) = true ∧ (witnessD7_001 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
