-- Prove2me | solution 1 for GlobalTheory.T.rank_two_consecutive_projector_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:51:30.82251+00:00
-- url     : https://prove2.me/submissions/aabde008-abf0-49c0-8492-df5fceab9fbf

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
theorem solution : GlobalTheory.LeviCut.RankTwo := by
  first | exact @GlobalTheory.LeviCut.RankTwoProof.rankTwo | exact GlobalTheory.LeviCut.RankTwoProof.rankTwo | (intros; apply GlobalTheory.LeviCut.RankTwoProof.rankTwo <;> assumption)
