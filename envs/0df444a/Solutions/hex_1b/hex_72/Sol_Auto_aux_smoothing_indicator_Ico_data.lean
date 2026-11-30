-- Prove2me | solution 1 for Auto.aux_smoothing_indicator_Ico_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:32:28.837556+00:00
-- url     : https://prove2.me/submissions/36993405-8af5-4c93-88bd-4cbbf84cf92b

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
    Integrable (aux_indicator (Set.Ico (0 : ℝ) 1)) ∧
    Measurable (aux_indicator (Set.Ico (0 : ℝ) 1)) ∧
    (∀ x : ℝ, |aux_indicator (Set.Ico (0 : ℝ) 1) x| ≤ 1) := by
  refine ⟨aux_smoothing_indicator_Ico_integrable, ?_, ?_⟩
  · exact measurable_const.indicator measurableSet_Ico
  · intro x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [aux_indicator, hx]
end Auto
