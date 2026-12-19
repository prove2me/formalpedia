-- Prove2me | Definitions.hex_e1.hex_08.Def_CVQC_CCZ_0c37d59fb7
-- name    : CVQC_CCZ_0c37d59fb7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:51:56.240612+00:00
-- url     : https://prove2.me/theorems/e1080659-4d37-56e0-9bfb-49f460e9d9e5
-- title:
--   CCZ Native Original Node Low Cells
-- statement:
--   - **CCZ Native Original Node Low Cells.** The original guarded low node contributes exactly its weighted authenticated survivors at a fixed public Pauli history.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeLowCells](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeLowCells.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeLowCells.lean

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

import Definitions.hex_64.hex_7d.Def_CVQC_CCZ_8f59a35d25



set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev Use := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Use
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Use

private theorem sumCleanCells {A B T D X : Type*} [AddCommMonoid X] [Fintype A] [Fintype B] [Fintype T]
    [Fintype D] {Y : B → Type*} [∀ b, Fintype (Y b)] (f : A × (Σ b, Y b × T × D) → X) :
    (∑ z, f z) = ∑ a, ∑ b, ∑ y, ∑ t, ∑ d, f (a,⟨b,y,t,d⟩) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma]

private theorem sumArbitraryCells {A B I T D X : Type*} [AddCommMonoid X] [Fintype A] [Fintype B]
    [Fintype I] [Fintype T] [Fintype D] {Y : B → Type*} [∀ b, Fintype (Y b)] {Z : D → Type*}
    [∀ d, Fintype (Z d)] (f : (Σ b, Y b × A × (Σ d, Z d × I × T)) → X) :
    (∑ z, f z) = ∑ b, ∑ y, ∑ a, ∑ d, ∑ r, ∑ i, ∑ l, f ⟨b,y,a,⟨d,r,i,l⟩⟩ := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma]

private theorem sumMoveThird {A B C X : Type*} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid X]
    (f : A → B → C → X) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sumMoveLastPair {A B C D X : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid X] (f : A → B → C → D → X) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := sumMoveThird _
    _ = _ := Finset.sum_congr rfl fun _ _ => sumMoveThird _

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Load := L.OriginalNodeLoadedReference node member

attribute [local irreducible] originalNodeOutsideBellSlice originalNodeOutsideParentRow

/-- The original guarded low node contributes exactly its weighted
authenticated survivors at a fixed public Pauli history. -/
theorem originalNodeOutsideCleanCells_eq {n : ℕ}
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (bad : Fin 14)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (clear : Fin 14 → RegisterBasis v 3 → ℂ)
    (hClear : ∀ i ≠ bad, clear i = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (live : RegisterKeys v 3) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (L.fullBankPlace node member)) out)
    (keep : Labels → Prop) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let Q := L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (L.originalNodeEncoderOuter node member split tr F G)
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Re := originalDecoderRetainedPauli (Ref := L.OriginalDecoderExternalReference node member)
      (originalDecoderReconstructedOutsidePauli bad syn)
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear i (a i)
    let A (i : Inactive v) (l : SyndromeRetiredBank v) := L.originalNodeOutsideParentRow node member split tr records
      (originalPlacedTailReports v cap F) (Q*Re) i l (authenticatedMagicColumn π live) out
    (∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
        L.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
          decoded d records (originalPlacedTailReports v cap F) Q live ψ out else 0) =
      ∑ h : OriginalCCZNodeRefinement split tr π cap F raw (some bad),
        (↑(originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep h) : ℂ) •
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, A i l := by
  intro raw records BF Q syn Re ψ A
  let ws := nativeOriginalSyndromeAccept v π
  let cell (w : ws) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
      (t : SyndromeRetiredBank v) (decoded : Fin 11 → BellLabel) :=
    (↑(originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep (bad := some bad) ⟨w,b,y,t,decoded⟩) : ℂ) •
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, A i l
  rw [Finset.sum_subtype ws (fun _ => Iff.rfl)]
  let f (h : OriginalCCZCleanRefinement split tr π raw) := cell h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  change _ = ∑ h, f h
  have hSum := sumCleanCells f
  rw [hSum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro decoded _
  rw [show ψ = fun a => originalNodeOneBadChildColumn v bad (clear bad) (fun _ : Unit => 1) a () from
    originalNodeChildrenProduct_oneBad clear bad hClear]
  have hClean := L.originalNodePhysicalOutsideBellSlice_cleanGuarded node member split tr π cap F decoded b bad q y
    aux (clear bad) s w w.2 d live (L.originalNodeEncoderOuter node member split tr F G) hLow opened order out hOut
  dsimp only at hClean
  rw [hClean]
  by_cases hk : keep (b,decoded)
  · rw [if_pos hk]
    let hasBell := Nonempty (OriginalDecoderLabelOutcomes π cap (originalNodeFieldSuffix F 143) decoded)
    let mass t := originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d (clear bad) w b y t decoded
    have hWeight (t : SyndromeRetiredBank v) :
        originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep (bad := some bad) ⟨w,b,y,t,decoded⟩ =
          if hasBell then mass t else 0 := if_pos hk
    by_cases hz : Nonempty (OriginalDecoderLabelOutcomes π cap (originalNodeFieldSuffix F 143) decoded)
    · have hz' : hasBell := hz
      simp only [f,cell,hWeight,if_pos hz,if_pos hz',Finset.smul_sum]
      exact sumMoveThird (fun (i : Inactive v) (l t : SyndromeRetiredBank v) => (↑(mass t) : ℂ) • A i l)
    · have hz' : ¬hasBell := hz
      simp only [f,cell,hWeight,if_neg hz,if_neg hz',Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
  · have hWeight (t : SyndromeRetiredBank v) :
        originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep (bad := some bad) ⟨w,b,y,t,decoded⟩ = 0 :=
      if_neg hk
    simp only [f,cell,hWeight,if_neg hk,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]

/-- A multi-bad original node keeps the exact normalized arbitrary
survivor with its original strict clear response weight. -/
theorem originalNodeOutsideArbitraryCells_eq {n : ℕ}
    [Fintype (L.Load node member)] [DecidableEq (L.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (clear : Fin 14 → RegisterBasis v 3 → ℂ)
    (live : RegisterKeys v 3) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (out : QState ambient) (keep : Labels → Prop) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let BF := originalNodeFieldSuffix F 143
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let Q := L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (L.originalNodeEncoderOuter node member split tr F G)
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear i (a i)
    let parent := originalCCZNodeRefinementParent split tr π cap F raw q s d clear fallback (bad := none)
    let A h (i : Inactive v) (l : SyndromeRetiredBank v) := L.originalNodeOutsideParentRow node member split tr records
      (originalPlacedTailReports v cap F) Q i l (packetBankPadMatrix π live *ᵥ parent h) out
    (∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b, ∑ w ∈ nativeOriginalSyndromeAccept v π,
      ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
        L.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
          decoded d records (originalPlacedTailReports v cap F) Q live ψ out else 0) =
      ∑ h : OriginalCCZNodeRefinement split tr π cap F raw none,
        (↑(originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep h) : ℂ) •
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, A h i l := by
  intro raw BF records Q ψ parent A
  let ws := nativeOriginalSyndromeAccept v π
  let cell (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) (w : ws)
      (decoded : Fin 11 → BellLabel) (z : OriginalDecoderLabelOutcomes π cap BF decoded)
      (i : Inactive v) (l : SyndromeRetiredBank v) :=
    let r : OriginalCCZNodeRefinement split tr π cap F raw none := ⟨b,y,w,decoded,z,i,l⟩
    (↑(originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep (bad := none) r) : ℂ) •
      ∑ i' : Inactive v, ∑ l' : SyndromeRetiredBank v, A r i' l'
  let f (r : OriginalCCZArbitraryRefinement split tr π cap BF raw) :=
    cell r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2
  change _ = ∑ r, f r
  have hSum := sumArbitraryCells f
  rw [hSum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_subtype ws (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun decoded _ => ?_
  by_cases hk : keep (b,decoded)
  · rw [if_pos hk]
    have h := (L.originalNodeOutsideBellSlice_normalized node member split tr π cap BF raw b q y (w+s.1)
      decoded d records (originalPlacedTailReports v cap F) Q live ψ fallback hFallback out).2
    rw [h]
    apply Finset.sum_congr rfl
    intro z _
    have hWeight (a : Inactive v) (r : SyndromeRetiredBank v) :
        originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep (bad := none) ⟨b,y,w,decoded,z,a,r⟩ =
          nativePlainMass (originalNodeArbitraryLocalParent split tr π cap BF raw b q y (w+s.1) decoded d z ψ a r) := if_pos hk
    simp only [f,cell,hWeight,Finset.smul_sum]
    exact sumMoveLastPair (fun (i : Inactive v) (l : SyndromeRetiredBank v)
      (a : Inactive v) (r : SyndromeRetiredBank v) =>
      (↑(nativePlainMass (originalNodeArbitraryLocalParent split tr π cap BF raw b q y (w+s.1) decoded d z ψ a r)) : ℂ) •
        A ⟨b,y,w,decoded,z,a,r⟩ i l)
  · have hWeight (z : OriginalDecoderLabelOutcomes π cap BF decoded) (a : Inactive v) (r : SyndromeRetiredBank v) :
        originalCCZNodeRefinementWeight split tr π cap F raw q s d clear keep (bad := none) ⟨b,y,w,decoded,z,a,r⟩ = 0 := if_neg hk
    simp only [f,cell,hWeight,if_neg hk,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


