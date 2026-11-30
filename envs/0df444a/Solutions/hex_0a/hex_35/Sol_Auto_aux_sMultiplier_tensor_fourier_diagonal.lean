-- Prove2me | solution 1 for Auto.aux_sMultiplier_tensor_fourier_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:34.029156+00:00
-- url     : https://prove2.me/submissions/3056dd5f-3e94-4f5f-b3c1-77f61f23d137

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_69.hex_5d.Thm_Auto_aux_fourierPlane_tensor
public import Theorems.hex_32.hex_f3.Thm_Auto_aux_squareRootGaussianDifference_fourier_diagonal
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A
public import Theorems.hex_c5.hex_81.Thm_Auto_sqrt_sq_add_sq_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (ξ : ℝ) :
    aux_fourierPlane (fun v : RealPlane =>
      sMultiplier γ i j v.1 * sMultiplier γ i j v.2) (ξ, -ξ) =
      if _h : γ.orientation i = 0 then
        (Auto.gaussian
          (Real.sqrt ((γ.scales i 0 (j - 1)) ^ 2 + (γ.scales i 1 (j - 1)) ^ 2) * ξ) -
          Auto.gaussian
            (Real.sqrt ((γ.scales i 0 j) ^ 2 + (γ.scales i 1 j) ^ 2) * ξ) : ℂ)
      else
        (Auto.gaussian
          (Real.sqrt 2 * γ.scales i 1 (j - 1) * ξ) -
          Auto.gaussian
            (Real.sqrt 2 * γ.scales i 1 j * ξ) : ℂ) := by
  by_cases h : γ.orientation i = 0
  · rw [dif_pos h, aux_fourierPlane_tensor, sMultiplier, dif_pos h]
    exact aux_squareRootGaussianDifference_fourier_diagonal
      (sqrt_sq_add_sq_mem_A (γ.scales_spaced i 0) (γ.scales_spaced i 1)) j ξ
  · rw [dif_neg h, aux_fourierPlane_tensor, sMultiplier, dif_neg h]
    exact aux_squareRootGaussianDifference_fourier_diagonal
      (smul_mem_A (γ.scales_spaced i 1) (Real.sqrt_pos.2 (by norm_num))) j ξ
end Auto
