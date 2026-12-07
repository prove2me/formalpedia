-- Prove2me | Definitions.hex_2b.hex_92.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_UnitAe
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_UnitAe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:13.765605+00:00
-- url     : https://prove2.me/theorems/2b9207c7-4ac1-5167-96be-3c1de664864a
-- title:
--   Unit Ae
-- statement:
--   Definitions and structural lemmas for Unit Ae, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/OrbitNormCounting/UnitAe.lean

import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_a6.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_IntUniq
import Definitions.hex_45.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_CptInt
import Definitions.hex_d0.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_OrbUnit
import Definitions.hex_c7.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_OrbZero
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
namespace UpperTheory.ConvolutionTheory.G3
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end UpperTheory.ConvolutionTheory.G3


