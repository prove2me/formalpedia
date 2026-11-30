-- Prove2me | solution 1 for Auto.aux_char_indicator_mul_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:03.650554+00:00
-- url     : https://prove2.me/submissions/611c694f-d5f9-49c7-914f-a7273ac4bde0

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
theorem _root_.solution (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    Integrable (fun y : ℝ => aux_indicator (Set.Icc 0 1) y * f (x - y)) := by
  have hcont : Continuous (fun y : ℝ => f (x - y)) :=
    hf.comp (continuous_const.sub continuous_id)
  rw [show (fun y : ℝ => aux_indicator (Set.Icc 0 1) y * f (x - y)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun y => f (x - y)) by
        funext y
        simp [aux_indicator, Set.indicator_apply],
    MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  exact hcont.integrableOn_Icc
end Auto
