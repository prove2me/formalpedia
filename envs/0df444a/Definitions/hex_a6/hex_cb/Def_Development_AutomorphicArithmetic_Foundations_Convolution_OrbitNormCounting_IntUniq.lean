-- Prove2me | Definitions.hex_a6.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_IntUniq
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_IntUniq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:21:36.813155+00:00
-- url     : https://prove2.me/theorems/a6cb58e7-b002-5447-aaca-52bb68cfd89f
-- title:
--   Int Uniq
-- statement:
--   Definitions and structural lemmas for Int Uniq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/OrbitNormCounting/IntUniq.lean

import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_f6.hex_6d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_Transl
import Definitions.hex_d1.hex_16.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ConjSep
import Definitions.hex_a5.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_ExistsNotMem
import Definitions.hex_c3.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_GalBase
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_62.hex_56.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_EventuallyMapMemMaximalCompactGL
import Definitions.hex_5e.hex_62.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_EventuallySeparableOfIntegralModel
import Definitions.hex_1d.hex_a4.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_UnitaryInvolutionStabilizesIntegralAtNonsplit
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


