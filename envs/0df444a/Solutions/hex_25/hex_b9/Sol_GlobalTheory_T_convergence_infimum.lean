-- Prove2me | solution 1 for GlobalTheory.T.convergence_infimum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:30:24.512891+00:00
-- url     : https://prove2.me/submissions/de8b0919-0963-4f2d-8655-e0f5f805b128

import Mathlib
import Definitions.hex_c3.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceInfimum
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_74.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceInfimumStatement
import Theorems.hex_d0.hex_c5.Thm_GlobalTheory_CompanionTheory_EGlue_ConvInfProof_convInf_of_discInf_topInf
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
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.DiscInf → GlobalTheory.CompanionTheory.EGlue.TopInf → GlobalTheory.CompanionTheory.EGlue.ConvInf := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.ConvInfProof.convInf_of_discInf_topInf | exact GlobalTheory.CompanionTheory.EGlue.ConvInfProof.convInf_of_discInf_topInf | (intros; apply GlobalTheory.CompanionTheory.EGlue.ConvInfProof.convInf_of_discInf_topInf <;> assumption)
end _root_.GlobalTheory.T
