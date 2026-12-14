-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_216
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.770492+00:00
-- url     : https://prove2.me/submissions/4ed90a10-91ff-4013-ba2a-3d5911903191

import Definitions.hex_32.hex_4f.Def_RealPinwheel_FiveSixths_WitnessD8_216
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 26, witnessCheck (witnessD8_216 j) = true ∧ (witnessD8_216 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
