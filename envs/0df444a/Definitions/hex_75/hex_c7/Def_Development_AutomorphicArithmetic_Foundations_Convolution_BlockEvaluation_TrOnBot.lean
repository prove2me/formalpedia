-- Prove2me | Definitions.hex_75.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TrOnBot
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TrOnBot
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:45:56.475784+00:00
-- url     : https://prove2.me/theorems/75c79301-fc76-5c96-9c58-ab7f5362a9d7
-- title:
--   Tr On Bot
-- statement:
--   Definitions and structural lemmas for Tr On Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/TrOnBot.lean

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
import Definitions.hex_9b.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_PowLeExpEventually
import Definitions.hex_25.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_Degree
import Definitions.hex_5d.hex_53.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_AbsDAtTop
import Definitions.hex_7a.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_SideEst
import Definitions.hex_d7.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TotalDegreeAevalLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction PositivityTheory.Rg.Fx PositivityTheory.Rg.Tf.Core


