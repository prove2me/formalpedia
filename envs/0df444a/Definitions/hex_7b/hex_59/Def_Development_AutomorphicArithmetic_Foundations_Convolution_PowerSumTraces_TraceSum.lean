-- Prove2me | Definitions.hex_7b.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TraceSum
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TraceSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:33:07.809638+00:00
-- url     : https://prove2.me/theorems/7b59dfc0-0295-5924-8593-154908e81e7d
-- title:
--   Trace Sum
-- statement:
--   Definitions and structural lemmas for Trace Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/TraceSum.lean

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
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C


