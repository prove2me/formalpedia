-- Prove2me | Definitions.hex_16.hex_b9.Def_WSubmissionThreeSumLightBlockSourceBatchProgram
-- name    : WSubmissionThreeSumLightBlockSourceBatchProgram
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:18:21.548097+00:00
-- url     : https://prove2.me/theorems/16b9fc08-344f-5370-8041-b7329016ca90
-- title:
--   W module Submission.ThreeSum.LightBlockSourceBatchProgram
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_15.hex_22.Def_WSubmissionThreeSumLightBlockSourceBatch
import Definitions.hex_0d.hex_27.Def_WSubmissionThreeSumLightBlockSourceRetainedProgram
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Closed actual source-bank catalog program

The existing 41-procedure library is retained unchanged. Two host procedures
are appended with their actual call indices, giving a fixed 43-procedure
program. The table contains no source-function oracle and no Q enumeration.
-/

namespace ThreeSum.LightBlockSourceBatchProgram

open Light SubsetAddress

set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

def program : Program := LightBlockSourceRetainedProgram.program ++
  [LightBlockSourceBatchStep.body 0,LightBlockSourceBatch.body 41]

/-- The original procedure indices are unchanged by appending the hosts. -/
def sourceProcs : LightBlockSourceRetainedHost.Procs program 0 :=
  ⟨1,2,3,4,5,22,rfl,rfl,rfl,rfl,
    ⟨6,12,⟨7,8,9,10,11,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,⟨14,15,16,17,rfl,rfl,rfl,⟨18,19,20,21,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ⟨23,24,25,rfl,rfl,
      ⟨26,27,28,40,29,30,31,32,33,34,35,36,37,38,39,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩

def programProcs : LightBlockSourceBatch.Procs program 42 :=
  ⟨41,⟨0,sourceProcs,rfl⟩,rfl⟩

theorem program_length : program.length=43 := rfl

theorem time_bound {count h J cut : ℕ} (hcut : cut ≤ J*(512*h)) :
    LightBlockSourceBatch.time count h J cut ≤
      (count+1)*(LightBlockSourceRetainedProgram.factor h J+720)*(downsetCap (J*(512*h)) cut+1) := by
  have ht := LightBlockSourceRetainedProgram.time_le_factor hcut
  have hc : 1 ≤ downsetCap (J*(512*h)) cut+1 := by omega
  have hb : LightBlockSourceRetainedHost.time h J cut+700 ≤
      (LightBlockSourceRetainedProgram.factor h J+700)*(downsetCap (J*(512*h)) cut+1) := by
    have hm := Nat.mul_le_mul_left 700 hc
    nlinarith
  have h20 : 20 ≤ (LightBlockSourceRetainedProgram.factor h J+720)*
      (downsetCap (J*(512*h)) cut+1) := by
    have hm := Nat.mul_le_mul_left (LightBlockSourceRetainedProgram.factor h J+720) hc
    omega
  unfold LightBlockSourceBatch.time LightBlockSourceBatchStep.time
  calc
    _ ≤ count*((LightBlockSourceRetainedProgram.factor h J+700)*
        (downsetCap (J*(512*h)) cut+1))+20 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left count (by simpa only [Nat.add_assoc] using hb)) 20
    _ ≤ count*((LightBlockSourceRetainedProgram.factor h J+720)*
        (downsetCap (J*(512*h)) cut+1))+
        (LightBlockSourceRetainedProgram.factor h J+720)*(downsetCap (J*(512*h)) cut+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left count (Nat.mul_le_mul_right _ (by omega))) h20
    _ = _ := by ring

end ThreeSum.LightBlockSourceBatchProgram
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


