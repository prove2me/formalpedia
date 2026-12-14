-- Prove2me | Definitions.hex_86.hex_b5.Def_WSubmissionWeightedGlobalLightTernaryTensorDriverSyntax
-- name    : WSubmissionWeightedGlobalLightTernaryTensorDriverSyntax
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:46:25.915906+00:00
-- url     : https://prove2.me/theorems/86b54268-2ff7-501e-a706-7683e5305115
-- title:
--   W module Submission.Weighted.Global.LightTernaryTensorDriverSyntax
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_3d.hex_e0.Def_WSubmissionWeightedSourceCountHost
import Definitions.hex_8a.hex_8b.Def_WSubmissionThreeSumLightTernaryTaggedChannel
import Definitions.hex_0c.hex_61.Def_WSubmissionThreeSumLightTernaryPairedPotentialBatch
import Definitions.hex_d3.hex_ef.Def_WSubmissionThreeSumLightTernaryTensorScatter
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! The actual fourth-channel driver. Its 106-cell immutable host header
holds the concrete SourceCountHost arguments. Slots20/43 point to the two
actual channel-weight arrays; slots104/105 hold wanted count/count output.
The only loops are real radix decoding, weighted source/count calls,
tensor stores, and the checked paired-potential arithmetic. -/
noncomputable section
namespace ThreeSum.LightWeightedGlobalTensorDriver
open Light

def countArgs : List Expr := (List.range 106).map (fun i => M (v 0 +' k i))

/-- Arguments: hostConfig, leftTagged,nLeft,rightTagged,nRight,J,
leftWeights,rightWeights,tensor,wantedCount,countOutput,quadScratch,
quadPowers,potentialColumns,potentialPowers. -/
def body (pPowers pRow pStep pPotentialBatch : ℕ) : Stmt :=
  .set 15 (v 5 +' k 2) ;;
  .call pPowers [v 12,k 5,v 15] 17 ;;
  .set 16 (M (v 12 +' k 4)) ;;
  .for 18 (v 16) (
    .call pRow [k 4,v 15,v 18,v 12,k 0,k 1,v 11,k 4] 19 ;;
    .call pStep [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,
      M (v 11),M (v 11 +' k 1),M (v 11 +' k 2),M (v 11 +' k 3),v 18,v 16] 20) ;;
  .call pPotentialBatch [v 8,v 15,v 9,v 13,v 14] 0

def time (K J nLeft nRight wantedCount hostTime : ℕ) : ℕ :=
  powTableTime 5+(J+2)^4*(LightWeightRow.time 4 ((J+2)^4)+
    LightTernaryTaggedChannel.time nLeft+LightTernaryTaggedChannel.time nRight+
    hostTime+LightTernaryTensorScatter.time wantedCount+2000)+
    LightTernaryPairedPotentialBatch.time K (J+2) wantedCount+1000


end ThreeSum.LightWeightedGlobalTensorDriver
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


