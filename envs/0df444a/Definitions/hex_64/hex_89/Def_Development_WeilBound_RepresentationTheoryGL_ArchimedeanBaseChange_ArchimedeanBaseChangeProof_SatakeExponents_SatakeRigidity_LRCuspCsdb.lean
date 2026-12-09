-- Prove2me | Definitions.hex_64.hex_89.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRCuspCsdb
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LRCuspCsdb
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T20:56:13.322826+00:00
-- url     : https://prove2.me/theorems/6489d155-aeb4-54a4-a0da-630707f0ef6a
-- title:
--   LRCusp Csdb
-- statement:
--   Definitions and structural lemmas for LRCusp Csdb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/LRCuspCsdb.lean

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_1b.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PInfAsc
import Definitions.hex_20.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PStagesB
import Definitions.hex_bb.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_AllPlaceRigidityResidual
import Definitions.hex_ed.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetOfStringsDeterminesPointsDegrees
import Definitions.hex_fa.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfinitesimalCharacterConjugate
import Definitions.hex_59.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantHermitianForm
import Definitions.hex_f1.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasure
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.Rig.B
open PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev nu (E : Type) [Field E] [NumberField E] (s : ℝ) : Formalism.L2.Host.HChar E := GlobalTheory.CuspRep.Model.absC E (s : ℂ)
def strSum (d : ℕ) (m : Multiset ℂ) : Multiset ℂ := ∑ k : Fin d, m.map (· + (spehExp d k : ℂ))
end PositivityTheory.Rg.BcB.F.Rig.B
end


