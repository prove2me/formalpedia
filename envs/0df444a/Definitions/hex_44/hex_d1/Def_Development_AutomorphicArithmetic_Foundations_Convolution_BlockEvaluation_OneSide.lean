-- Prove2me | Definitions.hex_44.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_OneSide
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_OneSide
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:43:58.598376+00:00
-- url     : https://prove2.me/theorems/44d1f5ac-797b-5036-a9bb-de2bc82a0311
-- title:
--   One Side
-- statement:
--   Definitions and structural lemmas for One Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/OneSide.lean

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_dd.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebBd
import Definitions.hex_48.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ChebClosed
import Definitions.hex_16.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OpBasics
import Definitions.hex_5c.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CommProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
section SlopeTestRemainingChoices
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Fx PositivityTheory.Rg.Tf.Core
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end SlopeTestRemainingChoices


