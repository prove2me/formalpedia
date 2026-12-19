-- Prove2me | Definitions.hex_08.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_IntPow
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_IntPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:40:50.719582+00:00
-- url     : https://prove2.me/theorems/0887cc34-daf4-5b30-8b11-d6397562703f
-- title:
--   Int Pow
-- statement:
--   Definitions and structural lemmas for Int Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/IntPow.lean

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_78.hex_38.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CvBasic
import Definitions.hex_ab.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HomConv
import Definitions.hex_ec.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_AdjInt
import Definitions.hex_29.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_Unimod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate
namespace UpperTheory.ConvolutionTheory.L1
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep (archGroup K n) H)
end
end UpperTheory.ConvolutionTheory.L1


