-- Prove2me | Definitions.hex_11.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SmoothDecay
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SmoothDecay
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:53:40.83762+00:00
-- url     : https://prove2.me/theorems/114a253f-55ac-551c-84fb-6ee9f65ac061
-- title:
--   Smooth Decay
-- statement:
--   Definitions and structural lemmas for Smooth Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SmoothDecay.lean

import Definitions.hex_7b.hex_11.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_DecayTraceClassAlt
import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_46.hex_68.Def_Development_AutomorphicArithmetic_TwistedTraces_CuspDecayFinsetSum
import Definitions.hex_43.hex_b2.Def_Development_AutomorphicArithmetic_TwistedTraces_CuspDecayOfRankZero
import Definitions.hex_00.hex_4b.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSumConvRealSmoothT
import Definitions.hex_2b.hex_bf.Def_Development_AutomorphicArithmetic_TwistedTraces_CuspDecayTensConvRealSmoothT
import Definitions.hex_da.hex_a9.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSumTensOfIsLeftSmooth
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


