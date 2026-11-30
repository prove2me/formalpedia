-- Prove2me | Definitions.hex_a8.hex_23.Def_Development_AutomorphicArithmetic_AdelicQuotients_QuotientMeasureSplit
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_QuotientMeasureSplit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:27:37.322001+00:00
-- url     : https://prove2.me/theorems/a8237288-f9ab-563f-bce7-5c42e2f4d9f5
-- title:
--   Quotient Measure Split
-- statement:
--   Definitions and structural lemmas for Quotient Measure Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/QuotientMeasureSplit.lean

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
import Definitions.hex_bb.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_NormEx
import Definitions.hex_7e.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotEq
import Definitions.hex_58.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotProd
import Definitions.hex_63.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory Topology
open scoped ENNReal


