-- Prove2me | Definitions.hex_a1.hex_90.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AmpRep
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AmpRep
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:11:55.410115+00:00
-- url     : https://prove2.me/theorems/a190b20d-343f-5974-9410-6e35c780b3b3
-- title:
--   Amp Rep
-- statement:
--   Definitions and structural lemmas for Amp Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/AmpRep.lean

import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Definitions.hex_40.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_RrTens
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_PrjFix
import Definitions.hex_aa.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CompatEx
import Definitions.hex_aa.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactSpec
import Definitions.hex_83.hex_bc.Def_Development_AutomorphicArithmetic_WhittakerHecke_FiniteTranslatesMatrixCoefficient
import Definitions.hex_ee.hex_cb.Def_Development_AutomorphicArithmetic_WhittakerHecke_TensorTestFunctionInvariantAndFiniteDimensionalS
import Definitions.hex_08.hex_98.Def_Development_AutomorphicArithmetic_WhittakerHecke_LiftOneRconvMemArchSmoothAndEnvelopingActionEq
import Definitions.hex_9f.hex_aa.Def_Development_AutomorphicArithmetic_WhittakerHecke_LiftOneRconvTensorModerateGrowthUniform
import Definitions.hex_c7.hex_62.Def_Development_AutomorphicArithmetic_WhittakerHecke_ZCSuccEqAndEnvelopingActionCompatible
import Definitions.hex_0d.hex_2e.Def_Development_AutomorphicArithmetic_WhittakerHecke_LocGLEqLocalEmbeddingAndKGLEqIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
section SlopeTestRemainingChoices
open MeasureTheory IsDedekindDomain GlobalTheory.CuspRep
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.BW UpperTheory.V
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
  {μ : Measure (normOneGL E n)} [μ.IsHaarMeasure]
end SlopeTestRemainingChoices
open MeasureTheory IsDedekindDomain GlobalTheory.CuspRep
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace


