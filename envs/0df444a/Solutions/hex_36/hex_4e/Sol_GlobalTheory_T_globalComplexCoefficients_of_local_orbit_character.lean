-- Prove2me | solution 1 for GlobalTheory.T.globalComplexCoefficients_of_local_orbit_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:13:13.668031+00:00
-- url     : https://prove2.me/submissions/829a0cfc-34ea-4cf6-a425-e8c262408ba0

import Mathlib
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G2OfLocalOrbitCharacter
import Definitions.hex_04.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_GlobalComplexCoefficients
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Definitions.hex_d8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantFactorsProd
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_5b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G2OfLocalOrbitCharacterStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e9.hex_bb.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_g2c
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.BCT PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : EllLocal → KapOrbAE → ChWMap → GlobalComplexCoefficients := by
  first | exact @GlobalTheory.CompanionTheory.resultantFactorHypotheses.g2c | exact GlobalTheory.CompanionTheory.resultantFactorHypotheses.g2c | (intros; apply GlobalTheory.CompanionTheory.resultantFactorHypotheses.g2c <;> assumption)
end _root_.GlobalTheory.T
