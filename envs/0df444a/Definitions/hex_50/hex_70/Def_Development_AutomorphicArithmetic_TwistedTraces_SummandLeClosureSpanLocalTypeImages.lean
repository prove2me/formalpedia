-- Prove2me | Definitions.hex_50.hex_70.Def_Development_AutomorphicArithmetic_TwistedTraces_SummandLeClosureSpanLocalTypeImages
-- name    : Development_AutomorphicArithmetic_TwistedTraces_SummandLeClosureSpanLocalTypeImages
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:00:47.907328+00:00
-- url     : https://prove2.me/theorems/50702fc0-51a9-5f71-8f4e-000d5b725217
-- title:
--   Summand Le Closure Span Local Type Images
-- statement:
--   Definitions and structural lemmas for Summand Le Closure Span Local Type Images, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/SummandLeClosureSpanLocalTypeImages.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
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
open GroundTheory.Automorphic.AutomorphicForm


