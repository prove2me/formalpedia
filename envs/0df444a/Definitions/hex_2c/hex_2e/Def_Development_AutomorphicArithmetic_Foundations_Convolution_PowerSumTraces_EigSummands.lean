-- Prove2me | Definitions.hex_2c.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSummands
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSummands
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:35:25.209203+00:00
-- url     : https://prove2.me/theorems/2c2efb94-cd4d-5cea-8a25-c9fd6cbfce03
-- title:
--   Eig Summands
-- statement:
--   Definitions and structural lemmas for Eig Summands, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/EigSummands.lean

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_7b.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TraceSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C
section SlopeTestRemainingChoices
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end SlopeTestRemainingChoices


