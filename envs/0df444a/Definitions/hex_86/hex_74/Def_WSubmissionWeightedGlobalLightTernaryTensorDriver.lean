-- Prove2me | Definitions.hex_86.hex_74.Def_WSubmissionWeightedGlobalLightTernaryTensorDriver
-- name    : WSubmissionWeightedGlobalLightTernaryTensorDriver
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:49:35.850426+00:00
-- url     : https://prove2.me/theorems/86742009-967b-54e3-9b3a-386ee67a7226
-- title:
--   W module Submission.Weighted.Global.LightTernaryTensorDriver
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_0e.hex_54.Def_WSubmissionWeightedGlobalLightTernaryQuarticStep
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.LightWeightedGlobalTensorDriver
open Light

def channelLibraries (xl yl zl xr yr zr : List ℤ) : Program :=
  ReportingHostRelocation.program (LightWeightedSourceCountHost.program xl yl zl xr yr zr)
    LightTernaryTaggedChannel.program

def quadLibraries (xl yl zl xr yr zr : List ℤ) : Program :=
  ReportingHostRelocation.program (channelLibraries xl yl zl xr yr zr) LightWeightRow.program

def potentialLibraries (xl yl zl xr yr zr : List ℤ) (K : ℕ) : Program :=
  ReportingHostRelocation.program (quadLibraries xl yl zl xr yr zr)
    (LightTernaryPairedPotential.program K)

def program (xl yl zl xr yr zr : List ℤ) (K : ℕ) : Program :=
  potentialLibraries xl yl zl xr yr zr K++
    [LightTernaryPairedPotentialBatch.body 141,LightTernaryTensorScatter.body,
      LightWeightedGlobalQuarticStep.body 135 134 148,body 142 138 149 147]

@[simp] theorem channelLibraries_length (xl yl zl xr yr zr : List ℤ) :
    (channelLibraries xl yl zl xr yr zr).length=138 := by
  simp [channelLibraries,ReportingHostRelocation.program,LightTernaryTaggedChannel.program]
@[simp] theorem quadLibraries_length (xl yl zl xr yr zr : List ℤ) :
    (quadLibraries xl yl zl xr yr zr).length=141 := by
  simp [quadLibraries,ReportingHostRelocation.program,LightWeightRow.program]
@[simp] theorem potentialLibraries_length (xl yl zl xr yr zr : List ℤ) (K : ℕ) :
    (potentialLibraries xl yl zl xr yr zr K).length=147 := by
  simp [potentialLibraries,ReportingHostRelocation.program,LightTernaryPairedPotential.program]
@[simp] theorem program_length (xl yl zl xr yr zr : List ℤ) (K : ℕ) :
    (program xl yl zl xr yr zr K).length=151 := by simp [program]

def entry : ℕ := 150

@[simp] theorem program_main (xl yl zl xr yr zr : List ℤ) (K : ℕ) :
    (program xl yl zl xr yr zr K)[entry]?=some (body 142 138 149 147) := by
  unfold program entry
  rw [show 150=(potentialLibraries xl yl zl xr yr zr K).length+3 by rw [potentialLibraries_length]]
  simp

end ThreeSum.LightWeightedGlobalTensorDriver
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


