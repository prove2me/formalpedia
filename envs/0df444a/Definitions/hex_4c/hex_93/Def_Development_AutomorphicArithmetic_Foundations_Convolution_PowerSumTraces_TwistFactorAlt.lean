-- Prove2me | Definitions.hex_4c.hex_93.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistFactorAlt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistFactorAlt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:18:31.096002+00:00
-- url     : https://prove2.me/theorems/4c932fc9-90fe-5537-8e4e-a531b71d3816
-- title:
--   Twist Factor Alt
-- statement:
--   Definitions and structural lemmas for Twist Factor Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/TwistFactorAlt.lean

import Definitions.hex_f7.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistFactor
import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_f5.hex_7a.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicMultiplicityTensorProduct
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


