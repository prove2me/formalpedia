-- Prove2me | solution 1 for Auto.aux_char_convolution_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:11:20.145824+00:00
-- url     : https://prove2.me/submissions/91eaf0ab-b4ec-4e4a-a6b5-e91d630db2f1

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_3a.hex_66.Thm_Auto_aux_char_indicator_mul_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    aux_realConvolution (aux_indicator (Set.Icc 0 1)) (fun x ↦ f x - g x) =
      fun x ↦ aux_realConvolution (aux_indicator (Set.Icc 0 1)) f x -
        aux_realConvolution (aux_indicator (Set.Icc 0 1)) g x := by
  funext x
  unfold aux_realConvolution
  rw [show (fun y : ℝ => aux_indicator (Set.Icc 0 1) y * (f (x - y) - g (x - y))) =
      fun y ↦ aux_indicator (Set.Icc 0 1) y * f (x - y) -
        aux_indicator (Set.Icc 0 1) y * g (x - y) by
        funext y
        ring,
    integral_sub (aux_char_indicator_mul_integrable f hf x)
      (aux_char_indicator_mul_integrable g hg x)]
end Auto
