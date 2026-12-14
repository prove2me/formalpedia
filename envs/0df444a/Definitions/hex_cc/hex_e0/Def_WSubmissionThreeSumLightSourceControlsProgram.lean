-- Prove2me | Definitions.hex_cc.hex_e0.Def_WSubmissionThreeSumLightSourceControlsProgram
-- name    : WSubmissionThreeSumLightSourceControlsProgram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:45:06.839837+00:00
-- url     : https://prove2.me/theorems/cce02d85-f7d0-573b-9eb3-20218b8347e2
-- title:
--   W module Submission.ThreeSum.LightSourceControlsProgram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_32.hex_26.Def_WSubmissionThreeSumLightSourceControls
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Closed source-dimension control program -/

namespace ThreeSum.LightSourceControlsProgram

open Light

def program : Program := LightDownsetSize.program ++
  [LightNatPower.body,log2Body,LightSourceControlsMax.body,
    LightSourceControlsSpan.body 11,LightSourceControls.body 9 0 10 12]

def programProcs : LightSourceControls.Procs program 13 :=
  ⟨9,0,10,12,11,1,2,3,4,5,6,7,8,rfl,rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem program_length : program.length=14 := rfl

end ThreeSum.LightSourceControlsProgram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


