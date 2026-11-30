-- Prove2me | solution 1 for Auto.aux_realConvolution_nRho_sigmaSq_positive_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:40.69795+00:00
-- url     : https://prove2.me/submissions/a83a6c4d-79a4-460c-994f-c6478d2f2624

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_5b.hex_31.Thm_Auto_aux_fourierReal_standardBumpRescale_sub
public import Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0
public import Theorems.hex_dc.hex_9c.Thm_Auto_aux_fourierReal_standardBumpRescale_sub_integrable
public import Theorems.hex_29.hex_fc.Thm_Auto_aux_real_eq_of_aux_fourierReal_eq
public import Theorems.hex_61.hex_7f.Thm_Auto_aux_fourierReal_realConvolution_nRho_sigmaSq_positive
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_ab.hex_8c.Thm_Auto_aux_realConvolution_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hpositive : 0 < ι.1.1) (hk : ¬ γ.k < n - 1) :
    realConvolution (nMultiplierRho γ hkn ι i j)
      (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j)) =
      fun x => standardBumpRescale ((2 : ℝ) ^ (ι.1.1 - 1) *
        γ.scales i 1 (j + (geometricDelta γ : ℤ))) x -
        standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
          γ.scales i 1 (j + (geometricDelta γ : ℤ))) x := by
  have hs : 0 < (2 : ℝ) ^ (ι.1.1 - 1) *
      γ.scales i 1 (j + (geometricDelta γ : ℤ)) :=
    mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 _ |>.1)
  have ht : 0 < (2 : ℝ) ^ ι.1.1 *
      γ.scales i 1 (j + (geometricDelta γ : ℤ)) :=
    mul_pos (zpow_pos (by norm_num) _) (γ.scales_spaced i 1 _ |>.1)
  apply aux_real_eq_of_aux_fourierReal_eq
  · exact aux_realConvolution_memW0 _ _ (nMultiplierRho_memW0 γ hkn ι i j)
      (aux_realConvolution_memW0 _ _ (sigmaMultiplier_memW0 γ ι i j)
        (sigmaMultiplier_memW0 γ ι i j))
  · exact Auto.aux_memW0_sub
      (aux_standardBumpRescale_memW0 hs) (aux_standardBumpRescale_memW0 ht)
  · exact aux_fourierReal_standardBumpRescale_sub_integrable _ _ hs ht
  · intro u
    calc
      aux_fourierReal (realConvolution (nMultiplierRho γ hkn ι i j)
          (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j))) u =
          FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
            (((2 : ℝ) ^ (ι.1.1 - 1) * γ.scales i 1
              (j + (geometricDelta γ : ℤ))) * u) -
            FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
              (((2 : ℝ) ^ ι.1.1 * γ.scales i 1
                (j + (geometricDelta γ : ℤ))) * u) :=
        aux_fourierReal_realConvolution_nRho_sigmaSq_positive γ hkn ι i j
          hzero hpositive hk u
      _ = aux_fourierReal (fun x =>
          standardBumpRescale ((2 : ℝ) ^ (ι.1.1 - 1) *
            γ.scales i 1 (j + (geometricDelta γ : ℤ))) x -
          standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
            γ.scales i 1 (j + (geometricDelta γ : ℤ))) x) u :=
        (aux_fourierReal_standardBumpRescale_sub _ _ u hs ht).symm
end Auto
