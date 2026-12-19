-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.L1.TY.prj_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:45:12.975265+00:00
-- url     : https://prove2.me/submissions/a711e3bc-fcad-4772-ad24-fd926fbad90b

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_bf.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactorAlt
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_f8.hex_30.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_FinTens
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_16.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OpBasics
import Definitions.hex_43.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistYA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate InnerProductSpace Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.L1.TY
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace UpperTheory.ConvolutionTheory.L1.TY
theorem _root_.solution {V : Submodule ℂ H} (hV : IsClosed (V : Set H)) (x y : H) (hy : y ∈ V)
    (h : ∀ w ∈ V, ⟪x - y, w⟫_ℂ = 0) : prj V x = y :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.le_topologicalClosure _ hy)
    fun w hw => h w (by rwa [hV.submodule_topologicalClosure_eq] at hw)
end UpperTheory.ConvolutionTheory.L1.TY
