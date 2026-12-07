-- Prove2me | solution 1 for GlobalTheory.T.closure_facts_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:39:44.213897+00:00
-- url     : https://prove2.me/submissions/3e59ae99-400f-471d-b897-b33dc84a7e9a

import Mathlib
import Definitions.hex_3f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdClose
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_14.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdCloseStatement
import Theorems.hex_fd.hex_bb.Thm_GlobalTheory_CompanionTheory_EGlue_mCloseFacts_holds
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.MCloseFacts := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.mCloseFacts_holds | exact GlobalTheory.CompanionTheory.EGlue.mCloseFacts_holds | (intros; apply GlobalTheory.CompanionTheory.EGlue.mCloseFacts_holds <;> assumption)
end _root_.GlobalTheory.T
