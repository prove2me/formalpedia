-- Prove2me | Definitions.hex_e3.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactorAlt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactorAlt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:13:49.242202+00:00
-- url     : https://prove2.me/theorems/e35c379e-399d-55f4-b927-91cb2952c512
-- title:
--   Summand Factor Alt
-- statement:
--   Definitions and structural lemmas for Summand Factor Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SummandFactorAlt.lean

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_a3.hex_99.Def_Development_AutomorphicArithmetic_TwistedTraces_LeClosureSpanAllOfCommutingUnitaryReps
import Definitions.hex_95.hex_ff.Def_Development_AutomorphicArithmetic_TwistedTraces_IntegralOperatorFixedInvariantOfLeftInvariantKer
import Definitions.hex_50.hex_70.Def_Development_AutomorphicArithmetic_TwistedTraces_SummandLeClosureSpanLocalTypeImages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf


