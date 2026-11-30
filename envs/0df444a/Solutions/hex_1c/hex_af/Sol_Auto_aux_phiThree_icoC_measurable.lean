-- Prove2me | solution 1 for Auto.aux_phiThree.icoC_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:33:15.861593+00:00
-- url     : https://prove2.me/submissions/d3c4794a-fab7-4c57-a0d9-2100fe7620d1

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
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution : Measurable icoC := by
  rw [show icoC = Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ : ℝ => (1 : ℂ)) by
    funext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;>
      simp [icoC, aux_indicator, hx]]
  exact measurable_const.indicator measurableSet_Ico
end Auto.aux_phiThree
