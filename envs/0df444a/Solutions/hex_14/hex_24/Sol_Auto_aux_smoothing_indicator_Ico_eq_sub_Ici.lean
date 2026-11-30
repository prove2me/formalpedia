-- Prove2me | solution 1 for Auto.aux_smoothing_indicator_Ico_eq_sub_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:14:47.544514+00:00
-- url     : https://prove2.me/submissions/e4dd9e7a-a4ec-4010-9048-83f34456fecb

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
theorem _root_.solution :
    aux_indicator (Set.Ico (0 : ℝ) 1) =
      fun x : ℝ => aux_indicator (Set.Ici 0) x - aux_indicator (Set.Ici 1) x := by
  funext x
  by_cases h0 : 0 ≤ x <;> by_cases h1 : 1 ≤ x
  all_goals simp [aux_indicator, Set.indicator_apply, h0, h1] <;> linarith
end Auto
