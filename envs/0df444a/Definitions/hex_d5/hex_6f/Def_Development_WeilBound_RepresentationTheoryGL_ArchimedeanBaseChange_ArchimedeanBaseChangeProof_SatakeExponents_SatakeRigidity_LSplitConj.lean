-- Prove2me | Definitions.hex_d5.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LSplitConj
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_LSplitConj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:20:10.646363+00:00
-- url     : https://prove2.me/theorems/d56fa95c-08ff-54a4-9563-a6b89df5195c
-- title:
--   LSplit Conj
-- statement:
--   Definitions and structural lemmas for LSplit Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SatakeRigidity/LSplitConj.lean

import Mathlib
import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_StFull
import Definitions.hex_0d.hex_11.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_SphLocProd
import Definitions.hex_51.hex_47.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_UnramB
import Definitions.hex_7f.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_SplitSph
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedOfSphericalVectorDictionary
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_23.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfIsCompAlongSplit
import Definitions.hex_28.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatGLOfInvT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.Rig
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end PositivityTheory.Rg.BcB.F.Rig
end


