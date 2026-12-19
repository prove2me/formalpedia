-- Prove2me | Definitions.hex_64.hex_7d.Def_CVQC_CCZ_8f59a35d25
-- name    : CVQC_CCZ_8f59a35d25
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:51:07.322414+00:00
-- url     : https://prove2.me/theorems/647d2af2-7884-529f-9834-7c60a5f36cff
-- title:
--   CCZ Native Original Node Refinement Law
-- statement:
--   - **CCZ Native Original Node Refinement Law.** A node with at most one bad child has its authenticated clear refinements. A node with several bad children keeps an arbitrary normalized retained column and its strict original Bell record.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeRefinementLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeRefinementLaw.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeRefinementLaw.lean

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

import Definitions.hex_cc.hex_44.Def_CVQC_CCZ_0b14d3790b



set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

private abbrev Use := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Code v) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Use

/-- A node with at most one bad child has its authenticated clear
refinements. A node with several bad children keeps an arbitrary
normalized retained column and its strict original Bell record. -/
abbrev OriginalCCZNodeRefinement {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Code v) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) : Option (Fin 14) → Type
  | some _ => OriginalCCZCleanRefinement split tr π raw
  | none => OriginalCCZArbitraryRefinement split tr π cap (originalNodeFieldSuffix F 143) raw

noncomputable instance {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Code v) (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v)
    (bad : Option (Fin 14)) : Fintype (OriginalCCZNodeRefinement split tr π cap F raw bad) := by
  cases bad <;> infer_instance

/-- The original current gadget choices restrict the same two strict
decoded label tables in either kind of retained row. -/
def originalCCZNodeRefinementLabels {v n : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4}
    {tr : Fin 4 ≃ Bool × Fin 2} {π : Code v} {cap : ℕ} {F : NativePacketPathFields n}
    {raw : Fin 14 → UseRawRecord v} :
    {bad : Option (Fin 14)} → OriginalCCZNodeRefinement split tr π cap F raw bad → Labels
  | some _, z => (z.2.1,z.2.2.2.2)
  | none, z => (z.1,z.2.2.2.1)

/-- Closed raw width and selected label checks retain a nonnegative
subprobability of the original clear refinements. -/
noncomputable def originalCCZNodeRefinementWeight {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Code v)
    (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (keep : Labels → Prop) :
    {bad : Option (Fin 14)} → OriginalCCZNodeRefinement split tr π cap F raw bad → ℝ
  | some i, z =>
      if keep (originalCCZNodeRefinementLabels (bad := some i) z) then
        originalCCZCleanRefinementWeight split tr π cap F raw i q
          ((nativeOriginalSyndromeMaskEquiv v).symm s) d (clear i) z
      else 0
  | none, z =>
      if keep (originalCCZNodeRefinementLabels (bad := none) z) then
        originalCCZArbitraryRefinementWeight split tr π cap (originalNodeFieldSuffix F 143) raw q s.1 d
          (fun a => ∏ i, clear i (a i)) z
      else 0

theorem originalCCZNodeRefinementWeight_keep {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Code v)
    (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (keep : Labels → Prop) {bad : Option (Fin 14)}
    (z : OriginalCCZNodeRefinement split tr π cap F raw bad) :
    originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep z =
      if keep (originalCCZNodeRefinementLabels (bad := bad) z) then
        originalCCZNodeRefinementWeight split tr π cap F raw q s d clear (fun _ => True) z else 0 := by
  cases bad <;> simp only [originalCCZNodeRefinementWeight,if_true]

/-- A normalized parent is either the authenticated clear magic column
or the unit normalization of its literal arbitrary clear row. -/
noncomputable def originalCCZNodeRefinementParent {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Code v)
    (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (fallback : RegisterBasis v 3 → ℂ) :
    {bad : Option (Fin 14)} → OriginalCCZNodeRefinement split tr π cap F raw bad → RegisterBasis v 3 → ℂ
  | some _, _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)
  | none, ⟨b,y,w,decoded,z,i,l⟩ =>
      originalUnitParent
        (originalNodeArbitraryLocalParent split tr π cap (originalNodeFieldSuffix F 143) raw b q y (w+s.1)
          decoded d z (fun a => ∏ i, clear i (a i)) i l) fallback

theorem originalCCZNodeRefinement_cast {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Code v) (cap : ℕ)
    {F F' : NativePacketPathFields n} {bad bad' : Option (Fin 14)} (hF : F = F') (hBad : bad = bad')
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (fallback : RegisterBasis v 3 → ℂ) (keep : Labels → Prop)
    (z : OriginalCCZNodeRefinement split tr π cap F (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) bad) :
    let raw (F : NativePacketPathFields n) := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let z' := cast (congrArg₂ (fun F b => OriginalCCZNodeRefinement split tr π cap F (raw F) b) hF hBad) z
    originalCCZNodeRefinementLabels (bad := bad) z = originalCCZNodeRefinementLabels (bad := bad') z' ∧
    originalCCZNodeRefinementParent split tr π cap F (raw F) q s d clear fallback z =
      originalCCZNodeRefinementParent split tr π cap F' (raw F') q s d clear fallback z' ∧
    originalCCZNodeRefinementWeight split tr π cap F (raw F) q s d clear keep z =
      originalCCZNodeRefinementWeight split tr π cap F' (raw F') q s d clear keep z' := by
  subst F'
  subst bad'
  exact ⟨rfl,rfl,rfl⟩

/-- The original low and arbitrary hidden weights are conditional
subprobabilities on each actual visible ciphertext cell. -/
theorem originalCCZNodeRefinementWeight_subprobability {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Code v)
    (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (hClear : ∀ i, nativePlainMass (clear i) = 1)
    (keep : Labels → Prop) (bad : Option (Fin 14)) :
    let W := originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep (bad := bad)
    (∀ z, 0 ≤ W z) ∧ ∑ z, W z ≤ 1 := by
  have restrict {I : Type} [Fintype I] (use : I → Prop) (f : I → ℝ)
      (hf : (∀ z, 0 ≤ f z) ∧ ∑ z, f z ≤ 1) :
      (∀ z, 0 ≤ (if use z then f z else 0)) ∧ (∑ z, if use z then f z else 0) ≤ 1 := by
    refine ⟨fun z => by split <;> simp only [hf.1 z,le_refl],?_⟩
    exact (Finset.sum_le_sum fun z _ => by split; exact le_rfl; exact hf.1 z).trans hf.2
  cases bad with
  | some i =>
    exact restrict _ _ (originalCCZCleanRefinementWeight_subprobability split tr π cap F raw i q
      ((nativeOriginalSyndromeMaskEquiv v).symm s) d (clear i) (hClear i).le)
  | none =>
    exact restrict _ _ (originalCCZArbitraryRefinementWeight_subprobability split tr π cap
      (originalNodeFieldSuffix F 143) raw q s.1 d (fun a => ∏ i, clear i (a i))
      (originalNodeChildrenProduct_weight clear hClear).le)

/-- Every nonzero outgoing clear weight carries the actual strict
original use, syndrome and Bell witness for its public reply word. -/
theorem originalCCZNodeRefinement_of_nonzero {v n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Code v)
    (cap : ℕ) (F : NativePacketPathFields n) (raw : Fin 14 → UseRawRecord v)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ) (keep : Labels → Prop) {bad : Option (Fin 14)}
    (z : OriginalCCZNodeRefinement split tr π cap F raw bad)
    (h : originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep (bad := bad) z ≠ 0) :
    let b := originalCCZNodeRefinementLabels (bad := bad) z
    keep b ∧
    Nonempty (Outcomes v split tr π raw b.1) ∧
    (∃ w, w ∈ nativeOriginalSyndromeAccept v π) ∧
    Nonempty (OriginalDecoderLabelOutcomes π cap (originalNodeFieldSuffix F 143) b.2) := by
  intro b
  have hk : keep b := by
    by_contra hn
    apply h
    cases bad <;> exact if_neg hn
  refine ⟨hk,?_⟩
  cases bad with
  | none =>
    obtain ⟨use,y,w,decoded,bell,i,l⟩ := z
    exact ⟨⟨y⟩,⟨w,w.2⟩,⟨bell⟩⟩
  | some i =>
    obtain ⟨w,use,y,t,decoded⟩ := z
    refine ⟨⟨y⟩,⟨w,w.2⟩,?_⟩
    by_contra hn
    apply h
    exact (if_pos hk).trans (if_neg hn)

end QSampVerif.TriorthogonalCCZ


