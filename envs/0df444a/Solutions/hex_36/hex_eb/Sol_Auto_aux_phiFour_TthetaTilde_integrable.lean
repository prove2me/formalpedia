-- Prove2me | solution 1 for Auto.aux_phiFour_TthetaTilde_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:12.599689+00:00
-- url     : https://prove2.me/submissions/a0a116e1-c2ef-4cb7-8130-e968693869ba

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_96.hex_bb.Thm_Auto_aux_thetaPrimitive_tilde_integrable
public import Theorems.hex_70.hex_52.Thm_Auto_aux_thetaPrimitive_x_theta_integrable
public import Theorems.hex_77.hex_8b.Thm_Auto_aux_thetaPrimitive_T_tilde_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    Integrable (aux_sd_T (windowBasedBumpFunctions.thetaTilde b)) := by
  rw [aux_thetaPrimitive_T_tilde_eq]
  exact (aux_thetaPrimitive_tilde_integrable b).add
    (aux_thetaPrimitive_x_theta_integrable b)
end Auto
