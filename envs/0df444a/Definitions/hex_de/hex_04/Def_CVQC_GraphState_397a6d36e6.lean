-- Prove2me | Definitions.hex_de.hex_04.Def_CVQC_GraphState_397a6d36e6
-- name    : CVQC_GraphState_397a6d36e6
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:47:06.228202+00:00
-- url     : https://prove2.me/theorems/de04bedd-fb7f-58b2-a51d-5f8812fe7299
-- title:
--   MBQC Original Selected Leaf Product
-- statement:
--   - **MBQC Original Selected Leaf Product.** Restrict a full graph output to one selected leaf, with all discarded clear coordinates fixed at their actual carried word.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalSelectedLeafProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedLeafProduct.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedLeafProduct.lean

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

import Definitions.hex_a7.hex_83.Def_CVQC_GraphState_7d4b252c36



set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev Row {I : Type*} (W : I → Type*) := Σ i : I, W i
private abbrev Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}

private theorem terminalSelection_discarded {A I S : Type*} (e : A ↪ I)
    (z : (I → Bool) × S) (i : Drop e) :
    (mbqcOriginalTerminalSelectionBasis e S z).1 i = z.1 i.val := rfl

private theorem terminalSelection_reference {A I S : Type*} (e : A ↪ I) (z : (I → Bool) × S) :
    (mbqcOriginalTerminalSelectionBasis e S z).2.2 = z.2 := rfl

/-- Restrict a full graph output to one selected leaf, with all
discarded clear coordinates fixed at their actual carried word. -/
def mbqcOriginalSelectedLeafColumn {J I : Type*} (U : J → Type*) (W : I → Type*)
    (copy : J ↪ I) (rows : Row U ↪ Row W)
    (factor : ∀ i, (W i → Bool) → ℂ) (discarded : Drop rows → Bool)
    (j : J) (u : U j → Bool) : ℂ :=
  let E := mbqcOriginalTerminalSelectionBasis rows Unit
  let bits (a : Row U) := if h : a.1 = j then u (h ▸ a.2) else false
  factor (copy j) (fun r => (E.symm (discarded,bits,())).1 ⟨copy j,r⟩)

/-- The common discarded clear word supplies a scalar from unselected
copies and one vector per selected copy. No selected leaf depends on
any other selected leaf's clear word. -/
theorem mbqcOriginalSelectedLeafProduct
    {J I S : Type*} [Fintype J] [Fintype I] (U : J → Type*) (W : I → Type*)
    (copy : J ↪ I) (rows : Row U ↪ Row W)
    (hCopy : ∀ a, (rows a).1 = copy a.1)
    (factor : ∀ i, (W i → Bool) → ℂ) (η : S → ℂ)
    (discarded : Drop rows → Bool) (x : (Row U → Bool) × S) :
    let E := mbqcOriginalTerminalSelectionBasis rows S
    let F := mbqcOriginalTerminalSelectionBasis rows Unit
    let dropped i := factor i (fun r => (F.symm (discarded,(fun _ => false),())).1 ⟨i,r⟩)
    let retained j := mbqcOriginalSelectedLeafColumn U W copy rows factor discarded j (fun r => x.1 ⟨j,r⟩)
    (∏ i, factor i (fun r => (E.symm (discarded,x)).1 ⟨i,r⟩)) * η (E.symm (discarded,x)).2 =
      (∏ j, retained j) * ((∏ i : Drop copy, dropped i.val) * η x.2) := by
  classical
  intro E F dropped retained
  let full := E.symm (discarded,x)
  have hSelected (a : Row U) : full.1 (rows a) = x.1 a := by
    have he := mbqcOriginalTerminalSelectionBasis_selected rows full a
    change (E full).2.1 a = _ at he
    rw [show E full = (discarded,x) from E.apply_symm_apply _] at he
    exact he.symm
  have hDiscarded (i : Drop rows) : full.1 i.val = discarded i := by
    have he := terminalSelection_discarded rows full i
    change (E full).1 i = _ at he
    rw [show E full = (discarded,x) from E.apply_symm_apply _] at he
    exact he.symm
  have hRef : full.2 = x.2 := by
    have he := terminalSelection_reference rows full
    change (E full).2.2 = _ at he
    rw [show E full = (discarded,x) from E.apply_symm_apply _] at he
    exact he.symm
  have hComplete (bits : Row U → Bool) (a : Row W) :
      (F.symm (discarded,bits,())).1 a =
        if h : a ∈ Set.range rows then bits ((Equiv.ofInjective rows rows.injective).symm ⟨a,h⟩) else discarded ⟨a,h⟩ := by
    let value := F.symm (discarded,bits,())
    by_cases h : a ∈ Set.range rows
    · rw [dif_pos h]
      let t := (Equiv.ofInjective rows rows.injective).symm ⟨a,h⟩
      have ht : rows t = a := congrArg Subtype.val ((Equiv.ofInjective rows rows.injective).apply_symm_apply ⟨a,h⟩)
      have he := mbqcOriginalTerminalSelectionBasis_selected rows value t
      change (F value).2.1 t = value.1 (rows t) at he
      rw [show F value = (discarded,bits,()) from F.apply_symm_apply _,ht] at he
      exact he.symm
    · rw [dif_neg h]
      have he := terminalSelection_discarded rows value ⟨a,h⟩
      change (F value).1 ⟨a,h⟩ = value.1 a at he
      rw [show F value = (discarded,bits,()) from F.apply_symm_apply _] at he
      exact he.symm
  let value (i : I) := factor i (fun r => full.1 ⟨i,r⟩)
  have hKeep (j : J) : value (copy j) = retained j := by
    let bits (a : Row U) := if h : a.1 = j then x.1 ⟨j,h ▸ a.2⟩ else false
    change factor (copy j) (fun r => full.1 ⟨copy j,r⟩) =
      factor (copy j) (fun r => (F.symm (discarded,bits,())).1 ⟨copy j,r⟩)
    apply congrArg (factor (copy j))
    funext r
    let a : Row W := ⟨copy j,r⟩
    rw [show full.1 ⟨copy j,r⟩ = full.1 a from rfl,show ⟨copy j,r⟩ = a from rfl,hComplete]
    by_cases h : a ∈ Set.range rows
    · rw [dif_pos h]
      let t := (Equiv.ofInjective rows rows.injective).symm ⟨a,h⟩
      have ht : rows t = a := congrArg Subtype.val ((Equiv.ofInjective rows rows.injective).apply_symm_apply ⟨a,h⟩)
      have hj : t.1 = j := copy.injective ((hCopy t).symm.trans (congrArg Sigma.fst ht))
      have hValue : full.1 a = x.1 t := (congrArg full.1 ht).symm.trans (hSelected t)
      rw [hValue]
      change x.1 t = bits t
      rcases t with ⟨i,r⟩
      change i = j at hj
      subst i
      simp only [bits,dif_pos rfl]
    · rw [dif_neg h]
      exact hDiscarded ⟨a,h⟩
  have hDrop (i : Drop copy) : value i.val = dropped i.val := by
    apply congrArg (factor i.val)
    funext r
    let a : Row W := ⟨i.val,r⟩
    have h : a ∉ Set.range rows := by
      rintro ⟨b,hb⟩
      exact i.property ⟨b.1,(hCopy b).symm.trans (congrArg Sigma.fst hb)⟩
    change full.1 a = (F.symm (discarded,(fun _ => false),())).1 a
    rw [hComplete,dif_neg h]
    exact hDiscarded ⟨a,h⟩
  let partition : J ⊕ Drop copy ≃ I := ((Equiv.ofInjective copy copy.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl fun i => i ∈ Set.range copy)
  change (∏ i, value i) * η full.2 = _
  rw [hRef,← partition.prod_comp value,Fintype.prod_sum_type]
  change ((∏ j : J, value (copy j)) * (∏ i : Drop copy, value i.val)) * η x.2 = _
  simp only [hKeep,hDrop,mul_assoc]

end

end QSampVerif


