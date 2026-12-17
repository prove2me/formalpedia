-- Prove2me | Definitions.hex_db.hex_84.Def_CVQC_Protocol_f5bd0df543
-- name    : CVQC_Protocol_f5bd0df543
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T03:29:23.278008+00:00
-- url     : https://prove2.me/theorems/db84c76d-aa06-5af5-91ce-4018ece86a6a
-- title:
--   Source Fault Roster
-- statement:
--   - **Source Fault Roster.** The affected copy numbers depend only on the public copy dimensions and the given defective source slots. An unused source slot has no owner.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolSourceFaultRoster](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSourceFaultRoster.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSourceFaultRoster.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74



set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- The affected copy numbers depend only on the public copy dimensions
and the given defective source slots. An unused source slot has no owner. -/
def mbqcPublicTouchedCopies {K : ℕ} (dimensions : List MBQCDimensions) (defects : Finset (Fin K)) : Finset ℕ :=
  (defects.image fun v => (mbqcCopyAtRound (dimensions.map MBQCDimensions.vertices) v.val).1).filter
    fun i => i < dimensions.length

theorem mbqcPublicTouchedCopies_card_le {K : ℕ} (dimensions : List MBQCDimensions) (defects : Finset (Fin K)) :
    (mbqcPublicTouchedCopies dimensions defects).card ≤ defects.card :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le

/-- The fixed public set agrees with the actual secret-selected MBQC
schedule at every compiled copy index. -/
theorem mbqcTouchedCopies_iff_public {K : ℕ} (plans : List MBQCCopyPlan) (defects : Finset (Fin K))
    (i : Fin plans.length) :
    i ∈ mbqcTouchedCopies plans defects ↔ i.val ∈ mbqcPublicTouchedCopies (plans.map MBQCCopyPlan.dimensions) defects := by
  unfold mbqcTouchedCopies mbqcPublicTouchedCopies mbqcSourceCopyOwner
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,List.length_map,i.isLt,and_true]
  rfl

/-- Geometric support of the defective source slots in the actual
protocol is independent of the private tape, permutation and trap mask. -/
theorem protocolSourceTouchedCopies_iff_public {K : ℕ} (lam : ℕ) (C : TargetCircuit) (first : ℕ) (tape : Str)
    (defects : Finset (Fin K)) (i : Fin (protocolRosterPlansFromTape lam C first tape).length) :
    i ∈ mbqcTouchedCopies (protocolRosterPlansFromTape lam C first tape) defects ↔
      i.val ∈ mbqcPublicTouchedCopies (protocolPreparationGeometry lam C) defects := by
  rw [← protocolRosterPlansFromTape_geometry lam C first tape]
  exact mbqcTouchedCopies_iff_public _ defects i

namespace PreparationLeafPlacement

variable {k : PreparationTreeKind} {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (L : PreparationLeafPlacement k v base ambient sourceRounds plans)

private theorem copyNumber_injective : Function.Injective (fun i : Fin L.selected.length => (L.copyIndex i).val) := by
  intro i j h
  exact List.nodup_iff_injective_getElem.mp L.distinct (Nat.add_left_cancel h)

private theorem card_selectedCopies_le (support : Finset ℕ) :
    ((Finset.univ : Finset (Fin L.selected.length)).filter fun i => (L.copyIndex i).val ∈ support).card ≤ support.card := by
  let chosen := (Finset.univ : Finset (Fin L.selected.length)).filter fun i => (L.copyIndex i).val ∈ support
  have hs : chosen.image (fun i => (L.copyIndex i).val) ⊆ support := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hi).2
  exact (Finset.card_image_of_injective _ L.copyNumber_injective).ge.trans (Finset.card_le_card hs)

/-- Each actual selected distillation tree has fewer than its failure
threshold of faulty leaves once the preparation bad class is excluded.
The detectable set describes the fixed measured-Pauli support. The
tail premise counts its selected copies outside the public source fault set. -/
theorem faultyLeafCount_lt {K : ℕ} (defects : Finset (Fin K)) (detectable : Finset ℕ) (h q₀ depth : ℕ)
    (hDefects : defects.card ≤ q₀) (hThreshold : h + q₀ < 2 ^ depth)
    (hOther :
      ((Finset.univ : Finset (Fin L.selected.length)).filter fun i =>
        (L.copyIndex i).val ∈ detectable \ mbqcPublicTouchedCopies (plans.map MBQCCopyPlan.dimensions) defects).card ≤ h) :
    ((Finset.univ : Finset (Fin L.selected.length)).filter fun i =>
      (L.copyIndex i).val ∈ detectable ∪ mbqcPublicTouchedCopies (plans.map MBQCCopyPlan.dimensions) defects).card < 2 ^ depth := by
  let touched := mbqcPublicTouchedCopies (plans.map MBQCCopyPlan.dimensions) defects
  let select (s : Finset ℕ) := (Finset.univ : Finset (Fin L.selected.length)).filter fun i => (L.copyIndex i).val ∈ s
  change (select (detectable ∪ touched)).card < _
  have hSplit : select (detectable ∪ touched) = select (detectable \ touched) ∪ select touched := by
    ext i
    simp only [select,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_sdiff]
    by_cases hi : (L.copyIndex i).val ∈ touched <;> simp [hi]
  have hTouched := (L.card_selectedCopies_le touched).trans ((mbqcPublicTouchedCopies_card_le _ defects).trans hDefects)
  rw [hSplit]
  exact ((Finset.card_union_le _ _).trans (Nat.add_le_add hOther hTouched)).trans_lt hThreshold

end PreparationLeafPlacement

/-- The chosen distillation depth absorbs both source defect supports
and the allowed detectable faults from the same selected copy indices. -/
theorem protocolSelection_below_distillation_threshold {K : ℕ} (lam : ℕ) (C : TargetCircuit)
    (first : ℕ) (tape : Str) (S U : Finset (Fin K)) (detectable : Finset ℕ)
    {kind : PreparationTreeKind} {base ambient sourceRounds : ℕ} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let plans := protocolRosterPlansFromTape lam C first tape
    let changed := mbqcPublicTouchedCopies (protocolPreparationGeometry lam C) (S ∪ U)
    ∀ (L : PreparationLeafPlacement kind v base ambient sourceRounds plans),
      S.card ≤ 8*μ → U.card ≤ 8*μ →
      ((Finset.univ : Finset (Fin L.selected.length)).filter fun i => (L.copyIndex i).val ∈ detectable \ changed).card ≤ μ^3 →
      ((Finset.univ : Finset (Fin L.selected.length)).filter fun i => (L.copyIndex i).val ∈ detectable ∪ changed).card < 2^depth := by
  intro μ v depth plans changed L hS hU hOther
  have hDefect : (S ∪ U).card ≤ 2*(8*μ) := (Finset.card_union_le _ _).trans (by omega)
  have hThreshold : μ^3+2*(8*μ) < 2^depth :=
    Nat.le_pow_clog (by decide) (μ^3+2*(8*μ)+1)
  have hChanged : mbqcPublicTouchedCopies (plans.map MBQCCopyPlan.dimensions) (S ∪ U) = changed := by
    rw [show plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C from
      protocolRosterPlansFromTape_geometry lam C first tape]
  have hCount := L.faultyLeafCount_lt (S ∪ U) detectable (μ^3) (2*(8*μ)) depth hDefect hThreshold (by rwa [hChanged])
  rwa [hChanged] at hCount

end QSampVerif


