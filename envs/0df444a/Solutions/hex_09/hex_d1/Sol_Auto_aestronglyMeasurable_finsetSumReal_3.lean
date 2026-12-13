-- Prove2me | solution 3 for Auto.aestronglyMeasurable_finsetSumReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:49.648034+00:00
-- url     : https://prove2.me/submissions/aa2a2b03-cc55-4590-8496-ef6eed8258ec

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold AEStronglyMeasurable; first | fun_prop | continuity | measurability | simp_all | aesop)
