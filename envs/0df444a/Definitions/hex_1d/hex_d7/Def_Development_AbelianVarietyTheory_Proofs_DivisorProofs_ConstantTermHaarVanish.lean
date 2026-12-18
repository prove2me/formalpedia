-- Prove2me | Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermHaarVanish
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermHaarVanish
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:53:05.415806+00:00
-- url     : https://prove2.me/theorems/1dd7befe-9809-5798-869a-acc9eb26691a
-- title:
--   Constant Term Haar Vanish
-- statement:
--   Definitions and structural lemmas for Constant Term Haar Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermHaarVanish.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ff.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAbsGtOne
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExistsStatement
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralAltBis
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBoundStatement
import Definitions.hex_38.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralsContinuousAutomorphicStatement
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumFirstStatement
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumSecondStatement
import Definitions.hex_c4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPolynomialCoefficientsInvariantStatement
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbsStatement
import Definitions.hex_d6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedAtGoodPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CtTyp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.CtTyp


