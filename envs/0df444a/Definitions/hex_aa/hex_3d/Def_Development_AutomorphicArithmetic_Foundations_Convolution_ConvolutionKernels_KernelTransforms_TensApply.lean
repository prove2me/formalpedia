-- Prove2me | Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:35:21.241207+00:00
-- url     : https://prove2.me/theorems/aa3dcf57-7907-5452-b201-b9ada4d2668a
-- title:
--   Tens Apply
-- statement:
--   Definitions and structural lemmas for Tens Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/TensApply.lean

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_8b.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensCont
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


