-- Prove2me | solution 1 for Auto.aux_phiThree.icoC_moment_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:51:39.185504+00:00
-- url     : https://prove2.me/submissions/13acdfe2-4ea8-4a41-921c-215d8ec48899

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
theorem _root_.solution (q : ℕ) :
    Integrable (fun x : ℝ => x ^ q • icoC x) := by
  rw [show (fun x : ℝ => x ^ q • icoC x) =
      Set.indicator (Set.Ico (0 : ℝ) 1) (fun x => x ^ q • (1 : ℂ)) by
        funext x
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;>
          simp [icoC, aux_indicator, hx]
    , MeasureTheory.integrable_indicator_iff measurableSet_Ico]
  exact ((continuous_id.pow q).smul continuous_const).integrableOn_Icc.mono_set
    Ico_subset_Icc_self
end Auto.aux_phiThree
