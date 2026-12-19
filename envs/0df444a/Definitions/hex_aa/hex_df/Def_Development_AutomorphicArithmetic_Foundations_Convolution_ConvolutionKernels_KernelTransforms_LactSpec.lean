-- Prove2me | Definitions.hex_aa.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactSpec
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:35:24.11848+00:00
-- url     : https://prove2.me/theorems/aadff597-2a2b-5fdd-9d49-7f9c81dfe57d
-- title:
--   Lact Spec
-- statement:
--   Definitions and structural lemmas for Lact Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/LactSpec.lean

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_20.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_InvSmooth
import Definitions.hex_b3.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CenterC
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


