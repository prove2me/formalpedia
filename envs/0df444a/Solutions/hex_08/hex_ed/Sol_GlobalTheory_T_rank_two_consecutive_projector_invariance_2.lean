-- Prove2me | solution 2 for GlobalTheory.T.rank_two_consecutive_projector_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T23:25:58.683973+00:00
-- url     : https://prove2.me/submissions/eaabebd9-8d44-49c3-97cc-47586cfd6b85

import Mathlib
import Definitions.hex_30.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoConsecutiveProjectorInvariance
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_20.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoConsecutiveProjectorInvarianceStatement
import Theorems.hex_17.hex_d1.Thm_GlobalTheory_LeviCut_RankTwoProof_rankTwo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.LeviCut.RankTwo := by
  first | exact @GlobalTheory.LeviCut.RankTwoProof.rankTwo | exact GlobalTheory.LeviCut.RankTwoProof.rankTwo | (intros; apply GlobalTheory.LeviCut.RankTwoProof.rankTwo <;> assumption)
end _root_.GlobalTheory.T
