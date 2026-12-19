-- Prove2me | Definitions.hex_8c.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RconvSlice
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RconvSlice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:43:40.852284+00:00
-- url     : https://prove2.me/theorems/8c2dfa79-1818-5e68-a8a1-df3d4d76e3f6
-- title:
--   Rconv Slice
-- statement:
--   Definitions and structural lemmas for Rconv Slice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/RconvSlice.lean

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_40.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RrTens
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_30.hex_56.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_SliceAct
import Definitions.hex_c1.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactConv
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
section SlopeTestRemainingChoices
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end SlopeTestRemainingChoices


