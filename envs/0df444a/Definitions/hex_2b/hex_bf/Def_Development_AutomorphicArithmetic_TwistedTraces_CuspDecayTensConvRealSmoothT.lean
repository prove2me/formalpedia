-- Prove2me | Definitions.hex_2b.hex_bf.Def_Development_AutomorphicArithmetic_TwistedTraces_CuspDecayTensConvRealSmoothT
-- name    : Development_AutomorphicArithmetic_TwistedTraces_CuspDecayTensConvRealSmoothT
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:50:17.435274+00:00
-- url     : https://prove2.me/theorems/2bbf1b3d-d408-58cf-a0b1-93fd41d7bfba
-- title:
--   Cusp Decay Tens Conv Real Smooth T
-- statement:
--   Definitions and structural lemmas for Cusp Decay Tens Conv Real Smooth T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/CuspDecayTensConvRealSmoothT.lean

import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_12.hex_7f.Def_Development_AutomorphicArithmetic_TwistedTraces_CuspDecayArchConvFinAvg
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsContDiffArchMatrixExtensionOfSmooth
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicArithmetic_TwistedTraces_TensConvEqArchConv
import Definitions.hex_a5.hex_f1.Def_Development_AutomorphicArithmetic_TwistedTraces_FinAvgTensOfLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped ContDiff


