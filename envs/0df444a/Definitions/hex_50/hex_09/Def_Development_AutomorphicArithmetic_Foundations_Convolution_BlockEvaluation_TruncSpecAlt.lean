-- Prove2me | Definitions.hex_50.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpecAlt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpecAlt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:44:25.879775+00:00
-- url     : https://prove2.me/theorems/50091c2c-0260-5b8e-b318-1711017a265e
-- title:
--   Trunc Spec Alt
-- statement:
--   Definitions and structural lemmas for Trunc Spec Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/TruncSpecAlt.lean

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_c6.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_GenPiecesK
import Definitions.hex_d2.hex_82.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ExistsFinMap
import Definitions.hex_fc.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_OpBound
import Definitions.hex_9f.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_MatrixEntryAbsSumUnitaryLieCoordinatesSplit
import Definitions.hex_f4.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_HasSumSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
open PositivityTheory.Rg.Fx


