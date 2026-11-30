-- Prove2me | solution 1 for Auto.aux_fourScaleGaussianRhoFrequency_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:48:59.674582+00:00
-- url     : https://prove2.me/submissions/28934081-d472-475c-a795-85429f9d9189

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_a0.hex_7d.Thm_Auto_aux_fourier_standardBump_range


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (muMinus muPlus lambdaMinus lambdaPlus nu xi : ℝ) :
    ∃ r : ℝ,
      fourScaleGaussianRhoFrequency
          (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
          muMinus muPlus lambdaMinus lambdaPlus nu xi = r := by
  rcases aux_fourier_standardBump_range (lambdaMinus * xi) with ⟨a, ha, hfa⟩
  rcases aux_fourier_standardBump_range (lambdaPlus * xi) with ⟨b, hb, hfb⟩
  refine ⟨(a - b) * Real.rpow
    (Auto.gaussian (muMinus * xi) -
      Auto.gaussian (muPlus * xi)) nu, ?_⟩
  unfold fourScaleGaussianRhoFrequency
  rw [hfa, hfb]
  norm_cast
end Auto
