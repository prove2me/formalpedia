-- Prove2me | solution 1 for Auto.aux_fourierPlane_lMultiplier_vertical_phiHat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:02.049467+00:00
-- url     : https://prove2.me/submissions/c7a3bbe3-ecb0-42d7-9096-a01081464a18

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_49.hex_69.Thm_Auto_aux_fourierPlane_lMultiplier_vertical
public import Theorems.hex_5b.hex_31.Thm_Auto_aux_fourierReal_standardBumpRescale_sub
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 = 0) (ξ : RealPlane) :
    aux_fourierPlane (lMultiplier γ ι i j) ξ =
      aux_fourierPlane (hMultiplier γ i j) ξ *
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (γ.scales i 1 (j + ι.1.2 - 1) * (ξ.1 + ξ.2)) -
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))
          (γ.scales i 1 (j + ι.1.2) * (ξ.1 + ξ.2))) := by
  rw [aux_fourierPlane_lMultiplier_vertical γ ι i j hzero ξ,
    aux_fourierReal_standardBumpRescale_sub]
  · exact aux_spacedSequence_pos (γ.scales_spaced i 1) _
  · exact aux_spacedSequence_pos (γ.scales_spaced i 1) _
end Auto
