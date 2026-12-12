-- Prove2me | solution 1 for OAI.MatroidProphet.bound_one_div_50000
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-12T20:50:35.426819+00:00
-- url     : https://prove2.me/submissions/cd26714d-346a-489a-93da-7343300f2822

import Definitions.hex_81.hex_e9.Def_MMatroidProphetStatement
import Theorems.hex_c8.hex_00.Thm_OAI_MatroidProphet_oneSample_matroid_prophet_improved_v2
set_option autoImplicit false
set_option maxHeartbeats 2000000

open OAI.MatroidProphet in
theorem solution : Bound (1 / 50000 : ℚ) := by
  have h := oneSampleAt_forget_seed_spec (c := (TightCorner.improvedRatio : ℝ))
    oneSample_matroid_prophet_improved_v2
  exact h
