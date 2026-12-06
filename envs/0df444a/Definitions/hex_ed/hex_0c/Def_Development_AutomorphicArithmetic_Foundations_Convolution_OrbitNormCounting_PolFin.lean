-- Prove2me | Definitions.hex_ed.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_PolFin
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_PolFin
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:10:22.484823+00:00
-- url     : https://prove2.me/theorems/ed0ca971-3f00-5c83-ac8e-c177f7533020
-- title:
--   Pol Fin
-- statement:
--   Definitions and structural lemmas for Pol Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/OrbitNormCounting/PolFin.lean

import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_21.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSetCharPolyCoeffBounded
import Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCharPolyCoeffBounded
import Definitions.hex_28.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticPolynomialsBoundedFinite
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


