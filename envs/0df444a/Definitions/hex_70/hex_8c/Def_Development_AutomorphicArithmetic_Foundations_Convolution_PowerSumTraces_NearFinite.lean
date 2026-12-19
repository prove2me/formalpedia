-- Prove2me | Definitions.hex_70.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_NearFinite
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_NearFinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:46:45.414715+00:00
-- url     : https://prove2.me/theorems/708c2d26-c6ab-5069-8df5-cb4ebca319b1
-- title:
--   Near Finite
-- statement:
--   Definitions and structural lemmas for Near Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/NearFinite.lean

import Definitions.hex_c6.hex_0a.Def_Development_AutomorphicArithmetic_TwistedTraces_CasimirEqOfOrthonormalBases
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSignedBasisLieSubalgebraExpCompact
import Definitions.hex_c3.hex_9a.Def_Development_AutomorphicArithmetic_TwistedTraces_NormCuspVecLGkActionLeOfAevalEqZero
import Definitions.hex_99.hex_2e.Def_Development_AutomorphicArithmetic_TwistedTraces_NormApplyLeOfLaplacianLowerBound
import Definitions.hex_c9.hex_04.Def_Development_AutomorphicArithmetic_TwistedTraces_ReInnerGeOfSpanEigenvectors
import Definitions.hex_40.hex_26.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalCuspFormsOfLevelAndDerivOpBound
import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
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


