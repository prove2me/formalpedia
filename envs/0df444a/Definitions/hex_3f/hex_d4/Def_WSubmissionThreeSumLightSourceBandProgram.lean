-- Prove2me | Definitions.hex_3f.hex_d4.Def_WSubmissionThreeSumLightSourceBandProgram
-- name    : WSubmissionThreeSumLightSourceBandProgram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:36:24.89409+00:00
-- url     : https://prove2.me/theorems/3fd4c5ea-4bb7-5fe7-90c6-70e5006aa0ee
-- title:
--   W module Submission.ThreeSum.LightSourceBandProgram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_43.hex_18.Def_WSubmissionThreeSumLightSourceBandSetup
import Definitions.hex_e2.hex_43.Def_WSubmissionThreeSumSourceBandCosts
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Closed original-band histogram and physical bucket program -/

namespace ThreeSum.LightSourceBandProgram

open Light

def program : Program :=
  LightSourceBucketOriginal.program ++
    [LightSourceBandStep.body 0,LightSourceBandBatch.body 9,
      LightSmallDivide.body,LightSourceBandSetup.body 11 10]

def originalProcs : LightSourceBucketOriginal.Procs program 0 :=
  ⟨1,6,⟨2,3,4,5,rfl,rfl,rfl,rfl,rfl⟩,⟨7,8,rfl,rfl,rfl⟩,rfl⟩

def programProcs : LightSourceBandSetup.Procs program 12 :=
  ⟨11,10,rfl,⟨9,⟨0,originalProcs,rfl⟩,rfl⟩,rfl⟩

theorem program_length : program.length=13 := rfl

end ThreeSum.LightSourceBandProgram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


