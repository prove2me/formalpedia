-- Prove2me | Definitions.hex_9f.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SideTrace
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SideTrace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:53:10.670482+00:00
-- url     : https://prove2.me/theorems/9f69d672-4cd8-5ea7-a14b-f427bc62214a
-- title:
--   Side Trace
-- statement:
--   Definitions and structural lemmas for Side Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SideTrace.lean

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_fb.hex_96.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistY
import Definitions.hex_bf.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactorAlt
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_3e.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ZBasic
import Definitions.hex_8d.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistPerm
import Definitions.hex_f6.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_InnerOps
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_5c.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CommProj
import Definitions.hex_85.hex_05.Def_Development_AutomorphicArithmetic_LyingOver_TypedVectorsLeFixedOfFitsLevel
import Definitions.hex_92.hex_26.Def_Development_AutomorphicArithmetic_LyingOver_ExistsPosConstTypedTestFunctionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.L1
open scoped ComplexConjugate Classical InnerProductSpace
namespace UpperTheory.ConvolutionTheory.L1.SideTr
section Hil
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Hil
section Ops
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
end Ops
section Ty
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E ≃ₐ[F] E} {n : ℕ} {q : Pl F} {w₀ : PlacesOver E q} (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure]
end Ty
end UpperTheory.ConvolutionTheory.L1.SideTr


