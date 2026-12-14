-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_052
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.29361+00:00
-- url     : https://prove2.me/submissions/67033e3a-95fe-4034-968e-0a13a868873e

import Definitions.hex_64.hex_f3.Def_RealPinwheel_FiveSixths_WitnessD7_052
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD7_052 j) = true ∧ (witnessD7_052 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
