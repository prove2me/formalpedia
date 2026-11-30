-- Prove2me | solution 1 for Auto.aux_fourierPlane_twoDimensionalGaussian_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:05.61655+00:00
-- url     : https://prove2.me/submissions/41d066f2-b8a7-479f-abb6-435fc33ace9f

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_69.hex_5d.Thm_Auto_aux_fourierPlane_tensor
public import Theorems.hex_89.hex_0d.Thm_Auto_aux_fourierReal_gaussianRescale

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (q : Fin 2 → ℝ)
    (hq : ∀ r, 0 < q r) (ξ η : ℝ) :
    aux_fourierPlane (twoDimensionalGaussian q 0) (ξ, η) =
      (Auto.gaussian (q 0 * ξ) *
        Auto.gaussian (q 1 * η) : ℂ) := by
  rw [show twoDimensionalGaussian q 0 =
      fun v : RealPlane => gaussianRescale (q 0) v.1 * gaussianRescale (q 1) v.2 by
        ext v
        simp [twoDimensionalGaussian, W]]
  rw [aux_fourierPlane_tensor,
    aux_fourierReal_gaussianRescale (q 0) (hq 0) ξ,
    aux_fourierReal_gaussianRescale (q 1) (hq 1) η]
end Auto
