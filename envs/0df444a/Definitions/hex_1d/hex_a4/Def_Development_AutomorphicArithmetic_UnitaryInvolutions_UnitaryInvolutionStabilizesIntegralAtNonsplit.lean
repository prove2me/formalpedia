-- Prove2me | Definitions.hex_1d.hex_a4.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_UnitaryInvolutionStabilizesIntegralAtNonsplit
-- name    : Development_AutomorphicArithmetic_UnitaryInvolutions_UnitaryInvolutionStabilizesIntegralAtNonsplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:11:35.212566+00:00
-- url     : https://prove2.me/theorems/1da49289-9d93-5678-b642-c4e7a795b7dd
-- title:
--   Unitary Involution Stabilizes Integral At Nonsplit
-- statement:
--   Definitions and structural lemmas for Unitary Involution Stabilizes Integral At Nonsplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnitaryInvolutions/UnitaryInvolutionStabilizesIntegralAtNonsplit.lean

import Definitions.hex_d0.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_OrbitNormCounting_NormCount
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_f6.hex_26.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_ExistsLocalQuadraticGaloisDataAtNonsplitPlace
import Definitions.hex_dd.hex_00.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_TwistedConjOfCharpolyMulGalConjEqOfSeparable
import Definitions.hex_88.hex_cf.Def_Development_AutomorphicArithmetic_UnitaryInvolutions_NormInOfFreeAlgebraOfCompleteQuadratic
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


