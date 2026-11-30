-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.fourScaleGaussianRho_integral_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:20.921032+00:00
-- url     : https://prove2.me/submissions/febe29c4-1e21-4c96-845e-0642b39e01f1

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_f5.hex_5f.Thm_Auto_aux_gaussianBumpDecomposition_lambdaMinus_pos
public import Theorems.hex_37.hex_a8.Thm_Auto_aux_gaussianBumpDecomposition_lambdaPlus_pos
public import Theorems.hex_f6.hex_5d.Thm_Auto_aux_gaussianBumpDecomposition_phiHat_continuous
public import Theorems.hex_e6.hex_2e.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_compactSupport
public import Theorems.hex_7d.hex_c1.Thm_Auto_aux_gaussianBumpDecomposition_rhoFrequency_continuous
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution
    (phi phiHat : ℝ → ℂ) (hphi : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    {muMinus muPlus lambdaMinus lambdaPlus nu : ℝ}
    (hmuMinus : 0 < muMinus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧
      2 * lambdaMinus ≤ lambdaPlus ∧ lambdaPlus ≤ muPlus)
    (hrho : MemW0 (fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu)) :
    ∫ x : ℝ, fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu x = 0 := by
  let f : ℝ → ℂ :=
    fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu
  let rho : ℝ → ℂ := fourScaleGaussianRho phiHat muMinus muPlus lambdaMinus lambdaPlus nu
  have hphiCont : Continuous phiHat :=
    aux_gaussianBumpDecomposition_phiHat_continuous phi phiHat hphi hphiHat
  have hlambdaMinus : 0 < lambdaMinus :=
    aux_gaussianBumpDecomposition_lambdaMinus_pos hmuMinus hscales.1
  have hlambdaPlus : 0 < lambdaPlus :=
    aux_gaussianBumpDecomposition_lambdaPlus_pos hmuMinus ⟨hscales.1, hscales.2.1⟩
  have hfCont : Continuous f := by
    exact aux_gaussianBumpDecomposition_rhoFrequency_continuous phiHat hphiCont hplateau
      hmuMinus hscales
  have hfSupp : HasCompactSupport f :=
    aux_gaussianBumpDecomposition_rhoFrequency_compactSupport phiHat hlambdaMinus hlambdaPlus
      hsupp muMinus muPlus nu
  have hfInt : Integrable f := hfCont.integrable_of_hasCompactSupport hfSupp
  have hrhoInt : Integrable rho := by
    exact Auto.aux_memW0_integrable_of_addHaar hrho
  have hFourierEq : FourierTransform.fourier f = fun x : ℝ => rho (-x) := by
    funext x
    simpa [f, rho, fourScaleGaussianRho] using
      (Real.fourierInv_eq_fourier_neg f (-x)).symm
  have hFourierInt : Integrable (FourierTransform.fourier f) := by
    rw [hFourierEq]
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hrhoInt
  have hFourierRho : FourierTransform.fourier rho = f := by
    change FourierTransform.fourier (FourierTransformInv.fourierInv f) = f
    exact hfCont.fourier_fourierInv_eq hfInt hFourierInt
  have hfZero : f 0 = 0 := by
    simp [f, fourScaleGaussianRhoFrequency]
  change ∫ x : ℝ, rho x = 0
  calc
    ∫ x : ℝ, rho x = FourierTransform.fourier rho 0 := by
      rw [Real.fourier_real_eq]
      simp
    _ = f 0 := congrFun hFourierRho 0
    _ = 0 := hfZero
end Auto.aux_caseTwo.ScratchCase2Fourier
