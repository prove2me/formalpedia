-- Prove2me | solution 1 for Auto.realConvolution_fourScaleRho_sigmaSq_eq_band
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:03:17.794465+00:00
-- url     : https://prove2.me/submissions/8a21d5c5-d6df-455d-ae38-80146a7b5ba7

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_e6.hex_32.Thm_Auto_fourierReal_realConvolution
public import Theorems.hex_ce.hex_2a.Thm_Auto_real_eq_of_fourierReal_eq
public import Theorems.hex_78.hex_e7.Thm_Auto_fourierReal_standardBumpRescale_sub_integrable
public import Theorems.hex_12.hex_56.Thm_Auto_fourScaleFrequency_mul_sqrt_sq_eq_phiDifference
public import Theorems.hex_76.hex_44.Thm_Auto_aux_fourScaleGaussianRho_memW0
public import Theorems.hex_bc.hex_2c.Thm_Auto_aux_fourierReal_re_fourScaleGaussianRho
public import Theorems.hex_5b.hex_31.Thm_Auto_aux_fourierReal_standardBumpRescale_sub
public import Theorems.hex_d9.hex_01.Thm_Auto_aux_memW0_re
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_ab.hex_8c.Thm_Auto_aux_realConvolution_memW0
public import Theorems.hex_53.hex_1b.Thm_Auto_aux_squareRootGaussianDifference_fourier
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    {a : ℤ → ℝ} (ha : SpacedSequence a) (j : ℤ)
    (lambdaMinus lambdaPlus : ℝ) (hlambdaMinus : 0 < lambdaMinus)
    (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * a (j - 1) ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ a j) :
    realConvolution
      (fun x => (fourScaleGaussianRho
        (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
        (a (j - 1)) (a j) lambdaMinus lambdaPlus (-1 : ℝ) x).re)
      (realConvolution (squareRootGaussianDifference a ha j)
        (squareRootGaussianDifference a ha j)) =
      fun x => standardBumpRescale lambdaMinus x - standardBumpRescale lambdaPlus x := by
  have hmuMinus : 0 < a (j - 1) := (ha (j - 1)).1
  have hmuPlus : 0 < a j := (ha j).1
  have hmuScale : 2 * a (j - 1) ≤ a j := by
    convert (ha (j - 1)).2 using 1; ring_nf
  have hrho : MemW0 (fun x => (fourScaleGaussianRho
      (FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)))
      (a (j - 1)) (a j) lambdaMinus lambdaPlus (-1 : ℝ) x).re) :=
    aux_memW0_re (aux_fourScaleGaussianRho_memW0 hmuMinus hmuPlus
      hlambdaMinus hlambdaPlus hscales (by norm_num))
  have hsigma : MemW0 (squareRootGaussianDifference a ha j) :=
    squareRootGaussianDifference_memW0 ha j
  apply real_eq_of_fourierReal_eq
  · exact aux_realConvolution_memW0 _ _ hrho
      (aux_realConvolution_memW0 _ _ hsigma hsigma)
  · exact Auto.aux_memW0_sub
      (aux_standardBumpRescale_memW0 hlambdaMinus)
      (aux_standardBumpRescale_memW0 hlambdaPlus)
  · exact fourierReal_standardBumpRescale_sub_integrable
      lambdaMinus lambdaPlus hlambdaMinus hlambdaPlus
  · intro u
    rw [fourierReal_realConvolution _ _ hrho
      (aux_realConvolution_memW0 _ _ hsigma hsigma) u,
      fourierReal_realConvolution _ _ hsigma hsigma u,
      aux_fourierReal_re_fourScaleGaussianRho hmuMinus hmuPlus
        hlambdaMinus hlambdaPlus hscales (by norm_num) u,
      aux_squareRootGaussianDifference_fourier ha j u,
      aux_fourierReal_standardBumpRescale_sub lambdaMinus lambdaPlus u
        hlambdaMinus hlambdaPlus]
    rw [← mul_assoc]
    exact fourScaleFrequency_mul_sqrt_sq_eq_phiDifference _ _ _ _ _ _ hmuMinus hmuScale
end Auto
