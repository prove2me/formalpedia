-- Prove2me | Definitions.hex_b0.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspTrBand
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspTrBand
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:43:53.616429+00:00
-- url     : https://prove2.me/theorems/b03cf39a-76a7-5031-ba9d-b0656ce9b202
-- title:
--   Cusp Tr Band
-- statement:
--   Definitions and structural lemmas for Cusp Tr Band, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/CuspTrBand.lean

import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_49.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSplit
import Definitions.hex_2c.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSummands
import Definitions.hex_3e.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandsSpan
import Definitions.hex_b5.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.C


