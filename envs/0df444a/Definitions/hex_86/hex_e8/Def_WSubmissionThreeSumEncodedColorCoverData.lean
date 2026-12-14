-- Prove2me | Definitions.hex_86.hex_e8.Def_WSubmissionThreeSumEncodedColorCoverData
-- name    : WSubmissionThreeSumEncodedColorCoverData
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:26:39.94086+00:00
-- url     : https://prove2.me/theorems/86e873f6-06b8-59c2-bd05-1c87221149e0
-- title:
--   W module Submission.ThreeSum.EncodedColorCoverData
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_c5.hex_de.Def_WSubmissionThreeSumSourceFiniteInputs
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Read source controls from the actually constructed local-cover header -/

namespace ThreeSum.EncodedColorCoverData

open Light GlobalEncoding LocalCoverBounds SourceFiniteInputs

theorem header_end (free h J : ℕ) : free+20 ≤ LightCoverKeyData.keyEnd free h J :=
  (LightLocalCoverRetention.base_le_nextFree (LightLocalCoverInit.base free) h).trans
    (LightCoverKeyData.afterCover_le_keyEnd free h J)

theorem source_controls {μ : ℕ → ℤ} {free h J : ℕ} (H : LightCoverKeyData.Stored μ free h J) :
    μ (free+6)=(localPrime h : ℤ) ∧ μ (free+7)=(localBucketCap h : ℤ) ∧
    μ (free+8)=(512*h : ℤ) ∧ μ (free+10)=(scheduleSize h : ℤ) ∧
    μ (free+12)=(maps free h : ℤ) ∧ μ (free+13)=(candidates free h : ℤ) ∧
    μ (free+14)=(leftCounts free h : ℤ) ∧ μ (free+15)=(rightCounts free h : ℤ) := by
  have h (i : ℕ) (hi : i < 20) := H.header.getD (i := i)
    (by simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
      LightLocalCoverMetadata.values] using hi) 0
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 6 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 7 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 8 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 10 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 12 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 13 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 14 (by omega)
    | simpa [LightLocalCoverInit.values,LightLocalParameters.values,LightLocalCounts.values,
        LightLocalCoverMetadata.values,maps,candidates,leftCounts,rightCounts] using h 15 (by omega)

end ThreeSum.EncodedColorCoverData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


