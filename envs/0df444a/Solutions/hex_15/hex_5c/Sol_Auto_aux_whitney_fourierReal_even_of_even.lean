-- Prove2me | solution 1 for Auto.aux_whitney_fourierReal_even_of_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:18:04.766937+00:00
-- url     : https://prove2.me/submissions/040f7cb4-d342-4154-9c40-cc1e47d0d796

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_1d.hex_c3.Thm_Auto_aux_fourierReal_eq_fourier


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (f : ℝ → ℝ)
    (heven : ∀ x : ℝ, f (-x) = f x) (xi : ℝ) :
    aux_fourierReal f (-xi) = aux_fourierReal f xi := by
  rw [aux_fourierReal_eq_fourier, aux_fourierReal_eq_fourier]
  change FourierTransform.fourier (fun x : ℝ => (f x : ℂ))
      ((LinearIsometryEquiv.neg ℝ) xi) = _
  rw [← Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ)
    (fun x : ℝ => (f x : ℂ)) xi]
  apply Real.fourier_congr_ae
  filter_upwards [] with x
  change (f (-x) : ℂ) = (f x : ℂ)
  rw [heven x]
end Auto
