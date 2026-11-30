-- Prove2me | solution 1 for Auto.rho_cfour_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:59:39.924055+00:00
-- url     : https://prove2.me/submissions/f8467883-2b1e-4e9e-9599-d1c28e549d47

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    0 ≤ C_fourScaleGaussianKernel N := by
  unfold C_fourScaleGaussianKernel C_smoothDecay2
  apply add_nonneg
  · apply mul_nonneg
    · apply mul_nonneg <;> positivity
    · exact (aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _)
  · apply mul_nonneg
    · positivity
    · exact (aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _)
end Auto
