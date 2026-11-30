-- Prove2me | solution 1 for Auto.aestronglyMeasurable_finsetSumReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:11:27.390503+00:00
-- url     : https://prove2.me/submissions/70fd36b9-6388-43a0-8ff5-71248c49fd16

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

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
namespace Auto
theorem _root_.solution {ι : Type*} (s : Finset ι) {μ : Measure α}
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  have heq : (∑ i ∈ s, g i) = fun x ↦ ∑ i ∈ s, g i x := by
    funext x
    simp
  rw [← heq]
  exact Finset.aestronglyMeasurable_sum _ hg
end Auto
