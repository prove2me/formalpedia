-- Prove2me | Definitions.hex_66.hex_cb.Def_WSubmissionThreeSumSourceControlLayout
-- name    : WSubmissionThreeSumSourceControlLayout
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:41:10.149504+00:00
-- url     : https://prove2.me/theorems/66cba7e5-095a-5abe-aa13-51171687c814
-- title:
--   W module Submission.ThreeSum.SourceControlLayout
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_d9.hex_d8.Def_WSubmissionThreeSumSourceBandBanksCosts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Arithmetic dimensions of the original shared source bank -/

namespace ThreeSum.SourceControlLayout

open GlobalEncoding LocalCoverBounds BlockSourceEncoding SubsetAddress

def scratch (J W logP logE : ℕ) : ℕ :=
  max (max (max ((W+1)^2+(W+1)) (logE+2)) (logP+5)) (J+1)

def stride (W K : ℕ) : ℕ := 5*K+2*W+4+2*(W+1)*K

def span (J W K S logP logE : ℕ) : ℕ :=
  S*stride W K+K+W+2+scratch J W logP logE

def word (J W K S logP logE : ℕ) : ℕ :=
  span J W K S logP logE+stride W K+J+W+K+S+logP+logE+(W+1)^2+30

theorem scratch_eq (h J : ℕ) :
    scratch J (J*(512*h)) (Nat.log 2 ((512*h)*localPrime h+1))
      (Nat.log 2 (LightBlockSourceBuild.endpointBound h J+1)) =
      LightBlockSourceRetainedHost.space 0 h J := by
  unfold scratch LightBlockSourceRetainedHost.space LightSourcePreparation.space
    LightBlockSourceHashes.space LightSourceMaskFlags.space LightSourceRetainedStages.space
    LightPascal.tableSize
  omega

theorem stride_eq (W cut : ℕ) :
    stride W (downsetCap W cut)=LightBlockSourceBatchLayout.stride W cut+2 := by
  unfold stride LightBlockSourceBatchLayout.stride LightBlockSourceBatchLayout.family
  ring

theorem span_eq (h J cut : ℕ) :
    span J (J*(512*h)) (downsetCap (J*(512*h)) cut) (LightBlockSourceCatalog.count h J)
      (Nat.log 2 ((512*h)*localPrime h+1)) (Nat.log 2 (LightBlockSourceBuild.endpointBound h J+1)) =
      SourceBandBankLayout.span h J cut := by
  unfold span
  rw [scratch_eq,stride_eq,SourceBandBanksCosts.span_eq]

def values (h J cut : ℕ) : List ℤ :=
  [downsetCap (J*(512*h)) cut,LightBlockSourceCatalog.count h J,SourceBandBankLayout.span h J cut]

end ThreeSum.SourceControlLayout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


