-- Prove2me | Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimplePotentialsAtNewformEigensystem
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimplePotentialsAtNewformEigensystem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T12:56:53.89355+00:00
-- url     : https://prove2.me/theorems/de9f02ba-1c4f-5bae-9d24-b93d097fde33
-- title:
--   Semisimple Potentials At Newform Eigensystem
-- statement:
--   Definitions and structural lemmas for Semisimple Potentials At Newform Eigensystem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimplePotentialsAtNewformEigensystem.lean

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_45.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJointGenEigenspaceIdempotentPolyStatement
import Definitions.hex_be.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraCocyclesGammaOneGammaZeroFiniteDimStatement
import Definitions.hex_02.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PotentialCocycleDehomogenisedLawsStatement
import Definitions.hex_ad.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumPotentialsCocycleEqStatement
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChosenDiamondMatrixLetterOperatorsCosetSumsStatement
import Definitions.hex_90.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDiamondCommuteModCoboundariesGamma1Gamma0Statement
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSemisimpleGeneralisedEigenNewformGamma1GammStatement
import Definitions.hex_7a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConjStatement
import Definitions.hex_38.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevelStatement
import Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionPropertiesStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
namespace GlobalTheory.KZ.SSPotBr
def opZ (N l w : ℕ) : Letter → Module.End ℂ (GlobalTheory.HeckeFamilyMatrices.Lev N l → Polynomial ℂ)
  | Letter.T q => GlobalTheory.HeckeFamilyMatrices.TqZ (GlobalTheory.HeckeFamilyMatrices.Lev N l) w q (sgD N l q)
  | Letter.U => GlobalTheory.HeckeFamilyMatrices.UlZ (GlobalTheory.HeckeFamilyMatrices.Lev N l) w l
  | Letter.D d => GlobalTheory.HeckeFamilyMatrices.DdZ (GlobalTheory.HeckeFamilyMatrices.Lev N l) w (sgD N l d)
section
open GlobalTheory.HeckeFamilyMatrices Polynomial
end
end GlobalTheory.KZ.SSPotBr
namespace GlobalTheory.KZ.SSPotBr
end GlobalTheory.KZ.SSPotBr


