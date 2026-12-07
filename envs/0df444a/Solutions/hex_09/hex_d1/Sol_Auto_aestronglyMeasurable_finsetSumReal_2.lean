-- Prove2me | solution 2 for Auto.aestronglyMeasurable_finsetSumReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:55.667475+00:00
-- url     : https://prove2.me/submissions/adbc52d9-9f34-4666-ad32-1f9c6d2dc5d4

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
theorem solution {ι : Type*} (s : Finset ι) {μ : Measure α}
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, g i x) μ := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
