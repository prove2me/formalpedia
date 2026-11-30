-- Prove2me | solution 1 for Auto.aux_gaussianDifference_fourier_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:47.399142+00:00
-- url     : https://prove2.me/submissions/8a1d624f-6a8b-41e2-ac90-71a3d4145356

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4f.hex_c6.Thm_Auto_aux_fourierPlane_sub
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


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
    aux_fourierPlane (gaussianDifference γ i j) (ξ, -ξ) =
      aux_fourierPlane (gammaGaussian γ i (j - 1)) (ξ, -ξ) -
        aux_fourierPlane (gammaGaussian γ i j) (ξ, -ξ) := by
  unfold gaussianDifference
  apply aux_fourierPlane_sub
  · exact Auto.aux_memW0_integrable_of_addHaar
      (aux_gammaGaussian_memW0 γ i (j - 1))
  · exact Auto.aux_memW0_integrable_of_addHaar
      (aux_gammaGaussian_memW0 γ i j)
end Auto
