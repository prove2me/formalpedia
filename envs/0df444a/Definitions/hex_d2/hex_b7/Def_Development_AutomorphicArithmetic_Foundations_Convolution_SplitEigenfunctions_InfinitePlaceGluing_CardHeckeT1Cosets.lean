-- Prove2me | Definitions.hex_d2.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_CardHeckeT1Cosets
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_CardHeckeT1Cosets
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:59:15.945054+00:00
-- url     : https://prove2.me/theorems/d2b79d47-10a6-5858-b3d0-c4bd6efcfa42
-- title:
--   Card Hecke T1 Cosets
-- statement:
--   Definitions and structural lemmas for Card Hecke T1 Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/InfinitePlaceGluing/CardHeckeT1Cosets.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_b9.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatHerm
import Definitions.hex_7a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitarisableOfIsLocCompCusp
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTjCosetsFiniteCardLe
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHeckeEigenvalueLeCardCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.ResW GlobalTheory.LFun Formalism.L2.Host
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
section Loc
variable {E : Type} [Field E] [NumberField E]
end Loc
section Glob
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
end Glob
end UpperTheory.ConvolutionTheory.RankTwoDescent
end


