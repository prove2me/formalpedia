-- Prove2me | Definitions.hex_45.hex_e4.Def_WSubmissionThreeSumEncodedColorSourcesCosts
-- name    : WSubmissionThreeSumEncodedColorSourcesCosts
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:57:38.859845+00:00
-- url     : https://prove2.me/theorems/45e4ff25-6379-5bd9-9d9a-ac1e10e30c31
-- title:
--   W module Submission.ThreeSum.EncodedColorSourcesCosts
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_9b.hex_20.Def_WSubmissionThreeSumLightEncodedColorSources
import Definitions.hex_93.hex_ef.Def_WSubmissionThreeSumSourceFiniteCosts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Original-size resource envelope for the actual source-header adapter -/

namespace ThreeSum.EncodedColorSourcesCosts

open Scales TrimScales BandScales

def time (n p U M : ℕ) : ℕ :=
  LightNatPower.time (blockCount (inputBits n))+SourceFiniteCosts.time n p U M+1000

theorem time_le {NL NR n p U M : ℕ} (hn : 0 < n) (hL : NL ≤ n) (hR : NR ≤ n) :
    LightEncodedColorSources.time NL NR (bandSize n) p (microHalf (inputBits n))
      (blockCount (inputBits n)) (mu n) U M ≤ time n p U M := by
  have h := SourceFiniteCosts.time_le (p := p) (U := U) (D := M) hn hL hR
  unfold LightEncodedColorSources.time time
  omega

theorem time_eq (n p U M : ℕ) :
    time n p U M=SourceFiniteCosts.time n p U M+20*blockCount (inputBits n)+1020 := by
  unfold time LightNatPower.time
  omega

end ThreeSum.EncodedColorSourcesCosts
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


