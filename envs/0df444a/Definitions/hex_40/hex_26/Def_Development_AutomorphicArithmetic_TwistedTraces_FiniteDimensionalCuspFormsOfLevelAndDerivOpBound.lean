-- Prove2me | Definitions.hex_40.hex_26.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalCuspFormsOfLevelAndDerivOpBound
-- name    : Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalCuspFormsOfLevelAndDerivOpBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:43:53.625625+00:00
-- url     : https://prove2.me/theorems/40266369-27c1-5686-a14e-3be7fef1bedf
-- title:
--   Finite Dimensional Cusp Forms Of Level And Deriv Op Bound
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Cusp Forms Of Level And Deriv Op Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalCuspFormsOfLevelAndDerivOpBound.lean

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_74.hex_d5.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsNhdsDisplacementLeHalfOfDerivOpBound
import Definitions.hex_b3.hex_ed.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsNhdsOneNormOneGLFactorization
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsApproximateIdentityIntegrated
import Definitions.hex_a2.hex_b8.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalOfCompactNearIdentity
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology


