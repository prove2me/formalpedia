-- Prove2me | solution 1 for GlobalTheory.T.single_gluing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:28:22.863941+00:00
-- url     : https://prove2.me/submissions/d67244a5-908e-4ce9-88a9-00460c6f47ff

import Mathlib
import Definitions.hex_1e.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleGluing
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_92.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleGluingStatement
import Theorems.hex_a2.hex_69.Thm_GlobalTheory_CompanionTheory_EGlue_OneStepProof_oneStep_of_parts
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
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.PairSlices → GlobalTheory.CompanionTheory.EGlue.PairRestrict → GlobalTheory.CompanionTheory.EGlue.PairFD → GlobalTheory.CompanionTheory.EGlue.SliceType → GlobalTheory.CompanionTheory.EGlue.PairStep₁ → GlobalTheory.CompanionTheory.EGlue.PairStep₂ → GlobalTheory.CompanionTheory.EGlue.HullGen → GlobalTheory.CompanionTheory.EGlue.CapEquiv → GlobalTheory.CompanionTheory.EGlue.OneStep := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.OneStepProof.oneStep_of_parts | exact GlobalTheory.CompanionTheory.EGlue.OneStepProof.oneStep_of_parts | (intros; apply GlobalTheory.CompanionTheory.EGlue.OneStepProof.oneStep_of_parts <;> assumption)
end _root_.GlobalTheory.T
