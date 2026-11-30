-- Prove2me | Definitions.hex_6b.hex_96.Def_Development_AutomorphicArithmetic_AdelicQuotients_QuotientHaarMeasurePushforward
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_QuotientHaarMeasurePushforward
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:29:16.079653+00:00
-- url     : https://prove2.me/theorems/6b967c7e-2910-4eab-82a3-f245fd87b2ff
-- title:
--   Quotient Haar Measure Pushforward
-- statement:
--   Definitions and structural lemmas for Quotient Haar Measure Pushforward, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/QuotientHaarMeasurePushforward.lean

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_bb.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_NormEx
import Definitions.hex_7e.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotEq
import Definitions.hex_95.hex_06.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory
open scoped ENNReal


