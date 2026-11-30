-- Prove2me | solution 1 for Auto.aux_smoothing_rescaled_theta_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:16:01.421833+00:00
-- url     : https://prove2.me/submissions/e85ddc97-be3d-41ec-baf9-1350e0414abd

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (ell : ℤ) :
    Integrable (aux_realRescaled ((2 : ℝ) ^ ell) (windowBasedBumpFunctions.theta b)) := by
  rw [show windowBasedBumpFunctions.theta b =
      aux_thetaBasic (fun y ↦ b.phi0 y) by rfl,
    aux_realRescaled_thetaBasic]
  exact (aux_bumpBasic_rescale_integrable b.phi0 ((2 : ℝ) ^ ell)
    (zpow_pos (by norm_num) _)).sub
    (aux_bumpBasic_rescale_integrable b.phi0 ((2 : ℝ) ^ (ell + 1))
      (zpow_pos (by norm_num) _))
end Auto
