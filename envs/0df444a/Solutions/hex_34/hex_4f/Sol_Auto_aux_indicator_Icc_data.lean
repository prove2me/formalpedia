-- Prove2me | solution 1 for Auto.aux_indicator_Icc_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:48:20.794541+00:00
-- url     : https://prove2.me/submissions/4e5de7a6-92db-4387-90c6-625d82d3253c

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
    Integrable (aux_indicator (Set.Icc (0 : ℝ) 1)) ∧
    Measurable (aux_indicator (Set.Icc (0 : ℝ) 1)) ∧
    (∀ x : ℝ, |aux_indicator (Set.Icc (0 : ℝ) 1) x| ≤ 1) := by
  let f : ℝ → ℝ := aux_indicator (Set.Icc (0 : ℝ) 1)
  have hfmem : MemLp f 1 volume := by
    exact memLp_indicator_const 1 measurableSet_Icc (1 : ℝ)
      (Or.inr measure_Icc_lt_top.ne)
  have hf : Integrable f := memLp_one_iff_integrable.mp hfmem
  have hfm : Measurable f := by
    dsimp [f, aux_indicator]
    exact measurable_const.indicator measurableSet_Icc
  have hbound : ∀ x : ℝ, |f x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [f, aux_indicator, hx]
  exact ⟨hf, hfm, hbound⟩
end Auto
