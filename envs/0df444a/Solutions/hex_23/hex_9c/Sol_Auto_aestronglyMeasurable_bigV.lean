-- Prove2me | solution 1 for Auto.aestronglyMeasurable_bigV
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:18:46.233045+00:00
-- url     : https://prove2.me/submissions/1a0e2945-87b1-44bc-bc2a-3fba79877c54

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_b1.hex_47.Thm_Auto_sum_sum_symForm
public import Theorems.hex_81.hex_49.Thm_Auto_aestronglyMeasurable_symForm
public import Theorems.hex_09.hex_d1.Thm_Auto_aestronglyMeasurable_finsetSumReal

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
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : AEStronglyMeasurable (fun x ↦ bigV f x) μ := by
  have heq : (fun x ↦ bigV f x) = fun x ↦ ∑ i : Fin N, ∑ j : Fin N, symForm f i j x :=
    funext fun x ↦ by rw [bigV, ← sum_sum_symForm]
  rw [heq]
  exact aestronglyMeasurable_finsetSumReal _ fun i _ ↦
    aestronglyMeasurable_finsetSumReal _ fun j _ ↦ aestronglyMeasurable_symForm hf i j
end Auto
