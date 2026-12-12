-- Prove2me | solution 1 for YM247.haar_ball_single_factor_induction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:35.389708+00:00
-- url     : https://prove2.me/submissions/a7618539-8a29-411b-bf5e-d92cb14734e2

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (j : Nat) (hj : j ≥ 2) :
    108 * 113^3 > 3 * 355^3 ∧
    36 * 113^2 > 3 * 355^2 ∧
    3 * (2 * j - 1) > 2 * j + 1 := by
  exact ⟨by decide, by decide, by omega⟩
