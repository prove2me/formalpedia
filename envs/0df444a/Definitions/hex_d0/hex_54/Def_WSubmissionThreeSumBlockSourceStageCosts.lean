-- Prove2me | Definitions.hex_d0.hex_54.Def_WSubmissionThreeSumBlockSourceStageCosts
-- name    : WSubmissionThreeSumBlockSourceStageCosts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:19:27.743331+00:00
-- url     : https://prove2.me/theorems/d054223f-7a90-571f-b9b2-487f3d19c241
-- title:
--   W module Submission.ThreeSum.BlockSourceStageCosts
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_0d.hex_27.Def_WSubmissionThreeSumLightBlockSourceRetainedProgram
import Definitions.hex_74.hex_c1.Def_WSubmissionThreeSumBlockSourceSharing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Charge of the actual shared-histogram source host to the encoder ledger

For each band index and occurrence vector the literal host constructs both
source families. The actual source-band and occurrence iterator is still
an outer composition obligation; this bound charges its body with the
existing exact finite counts and introduces no output-subset factor.
-/

namespace ThreeSum.BlockSourceStageCosts

open Scales TrimScales StageBounds CostLedger BlockSourceSharing

def work (n : ℕ) : ℕ :=
  bandCount n*scheduleCount n*LightBlockSourceRetainedHost.time
    (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n)

theorem work_le_encoderCount (n : ℕ) :
    work n ≤ LightBlockSourceRetainedProgram.factor
      (microHalf (inputBits n)) (blockCount (inputBits n))*(256*mu n+2)*encoderCount n := by
  have hcut : mu n ≤ blockCount (inputBits n)*(512*microHalf (inputBits n)) := by
    rw [width_eq]
    omega
  have ht := LightBlockSourceRetainedProgram.time_le_factor hcut
  rw [width_eq] at ht
  have hd := downset_add_one_le_fullOutputs n
  have he : bandCount n*scheduleCount n*fullOutputs n ≤ encoderCount n := by
    calc
      _ ≤ 2*(bandCount n*scheduleCount n*fullOutputs n) :=
        Nat.le_mul_of_pos_left _ (by omega)
      _ = encoderCount n := by unfold encoderCount; ring
  unfold work
  calc
    _ ≤ bandCount n*scheduleCount n*
        (LightBlockSourceRetainedProgram.factor (microHalf (inputBits n))
          (blockCount (inputBits n))*((256*mu n+2)*fullOutputs n)) :=
      Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hd))
    _ = LightBlockSourceRetainedProgram.factor (microHalf (inputBits n))
        (blockCount (inputBits n))*(256*mu n+2)*(bandCount n*scheduleCount n*fullOutputs n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

end ThreeSum.BlockSourceStageCosts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


