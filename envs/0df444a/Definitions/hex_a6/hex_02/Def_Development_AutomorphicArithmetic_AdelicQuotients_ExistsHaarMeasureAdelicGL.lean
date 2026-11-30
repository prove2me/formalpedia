-- Prove2me | Definitions.hex_a6.hex_02.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsHaarMeasureAdelicGL
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_ExistsHaarMeasureAdelicGL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:23:11.543066+00:00
-- url     : https://prove2.me/theorems/a602c6b1-8b14-4b48-8850-97c91e6a6fd2
-- title:
--   Exists Haar Measure Adelic GL
-- statement:
--   Definitions and structural lemmas for Exists Haar Measure Adelic GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/ExistsHaarMeasureAdelicGL.lean

import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory Topology Filter


