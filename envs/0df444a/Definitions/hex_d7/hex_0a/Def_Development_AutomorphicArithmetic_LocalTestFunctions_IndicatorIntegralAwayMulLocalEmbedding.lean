-- Prove2me | Definitions.hex_d7.hex_0a.Def_Development_AutomorphicArithmetic_LocalTestFunctions_IndicatorIntegralAwayMulLocalEmbedding
-- name    : Development_AutomorphicArithmetic_LocalTestFunctions_IndicatorIntegralAwayMulLocalEmbedding
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:13:11.708609+00:00
-- url     : https://prove2.me/theorems/d70ae942-91bc-5423-b0c3-8e685dd98e13
-- title:
--   Indicator Integral Away Mul Local Embedding
-- statement:
--   Definitions and structural lemmas for Indicator Integral Away Mul Local Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalTestFunctions/IndicatorIntegralAwayMulLocalEmbedding.lean

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_PrjFix
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_ab.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HomConv
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise


