-- Prove2me | solution 1 for Auto.hMultiplier_vanishing_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:50:19.251102+00:00
-- url     : https://prove2.me/submissions/8e46e7fc-3a9e-44a8-8677-82300b724864

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier
public import Theorems.hex_c0.hex_87.Thm_Auto_hMultiplier_fourier_diagonal_vanishing
public import Theorems.hex_9b.hex_30.Thm_Auto_aux_fourierReal_diagonalSlice
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (z : ℝ) :
    (∫ p : ℝ, hMultiplier γ i j (z + p, p)) = 0 := by
  have hH : MemW0 (hMultiplier γ i j) := hMultiplier_memDoubleSequence γ i j
  let L : ℝ → ℝ := fun u => ∫ p : ℝ, hMultiplier γ i j (u + p, p)
  have hS : MemW0 (fun q : RealPlane => hMultiplier γ i j (aux_diagonalShear q)) :=
    Auto.aux_memW0_comp_continuousLinearEquiv hH
      aux_diagonalShear
  have hL : MemW0 L := by
    have hslice := Auto.aux_memW0_integral_slice_of_addHaar hS
    have hslice_eq :
        (fun u : ℝ => ∫ v : ℝ,
          hMultiplier γ i j (aux_diagonalShear (u, v))) = L := by
      funext u
      dsimp [L, aux_diagonalShear]
    rw [hslice_eq] at hslice
    exact hslice
  have hLInt : Integrable (fun u : ℝ => (L u : ℂ)) :=
    (Auto.aux_memW0_integrable_of_addHaar hL).ofReal
  have hLCont : Continuous (fun u : ℝ => (L u : ℂ)) :=
    Complex.continuous_ofReal.comp hL.1
  have hFourierZero (ξ : ℝ) :
      FourierTransform.fourier (fun u : ℝ => (L u : ℂ)) ξ = 0 := by
    rw [← aux_fourierReal_eq_fourier]
    change aux_fourierReal (fun u : ℝ => ∫ p : ℝ, hMultiplier γ i j (u + p, p)) ξ = 0
    rw [aux_fourierReal_diagonalSlice (hMultiplier γ i j) hH]
    exact hMultiplier_fourier_diagonal_vanishing γ i j ξ
  have hFourierInt : Integrable (FourierTransform.fourier (fun u : ℝ => (L u : ℂ))) := by
    apply (integrable_zero ℝ ℂ volume).congr
    filter_upwards [] with ξ
    exact (hFourierZero ξ).symm
  have hinv : FourierTransformInv.fourierInv
      (FourierTransform.fourier (fun u : ℝ => (L u : ℂ))) =
      fun u : ℝ => (L u : ℂ) :=
    hLCont.fourierInv_fourier_eq hLInt hFourierInt
  have hzeroC : (L z : ℂ) = 0 := by
    calc
      (L z : ℂ) = FourierTransformInv.fourierInv
          (FourierTransform.fourier (fun u : ℝ => (L u : ℂ))) z :=
        (congrFun hinv z).symm
      _ = FourierTransformInv.fourierInv (0 : ℝ → ℂ) z := by
        change VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ)
            (FourierTransform.fourier (fun u : ℝ => (L u : ℂ))) z =
          VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) 0 z
        apply congrFun
        apply VectorFourier.fourierIntegral_congr_ae 𝐞 volume (-innerₗ ℝ)
        filter_upwards [] with ξ
        exact hFourierZero ξ
      _ = 0 := by
        change VectorFourier.fourierIntegral 𝐞 volume (-innerₗ ℝ) (0 : ℝ → ℂ) z = 0
        unfold VectorFourier.fourierIntegral
        simp
  have hzero : L z = 0 := by
    exact_mod_cast hzeroC
  simpa [L] using hzero
end Auto
