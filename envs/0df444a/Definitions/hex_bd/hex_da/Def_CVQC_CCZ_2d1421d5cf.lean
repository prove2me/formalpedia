-- Prove2me | Definitions.hex_bd.hex_da.Def_CVQC_CCZ_2d1421d5cf
-- name    : CVQC_CCZ_2d1421d5cf
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:45:23.298049+00:00
-- url     : https://prove2.me/theorems/bddaa0c7-49fd-5162-a6d5-177b35af7397
-- title:
--   CCZ Native Original Frontier Clean Slice
-- statement:
--   - **CCZ Native Original Frontier Clean Slice.** The physical below-threshold one-bad Bell slice supplies the authenticated next parent with precisely the subprobability coefficient of its clear refinement.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierCleanSlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierCleanSlice.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierCleanSlice.lean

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

import Definitions.hex_6b.hex_30.Def_CVQC_CCZ_bd406c8fd1



set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11200
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- The physical below-threshold one-bad Bell slice supplies the authenticated
next parent with precisely the subprobability coefficient of its clear refinement. -/
theorem originalNodeFrontierBellSlice_clean {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : Mask v)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ)
    (s : SynWord v) (syn : SyndromeRegisters (Pad (Positions v))) (hs : s ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let BF := originalNodeFieldSuffix F 143
    let sm := nativeOriginalSyndromeMaskEquiv v syn
    let C := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (C*Sᴴ) (F.raw 141) sm
    let Q := originalDecoderDirectOuter cap BF π decoded d ((J*H)*Wᴴ)
    let R := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let ψ (a : Fin 14 → RegisterBasis v 3) :=
      originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) a ()
    P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap BF raw b q y (s+sm.1)
      decoded d records tail Q k ψ column done future ρ external =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ t : SyndromeRetiredBank v,
        (↑(originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y t decoded) : ℂ) •
            P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail (Q*R) i l
              (authenticatedMagicColumn π k) column done future ρ external := by
  intro BF sm C S W J H Q R ψ
  have hFixed := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G π cap F decoded sm d
  have hCell := P.originalNodeFrontierBellSlice_eq_cellMean node member gates reports hDigits hSlots
    split tr π cap BF raw b q y (s+sm.1) decoded d records tail Q hFixed k ψ opened order column hOrder ρ external hρ hExt
  let cardB : ℂ := (Fintype.card (Fin 11 → BellWord v) : ℂ)
  have hCard : cardB ≠ 0 := by dsimp only [cardB]; exact_mod_cast Fintype.card_ne_zero
  have hLowCell := P.originalNodeOneBadLowBellFrontier_mean node member gates reports hDigits hSlots split tr
    records tail π cap F decoded raw b bad q y aux magic s syn hs d k G hWidth hLow opened order column hOrder ρ external hρ hExt
  dsimp only at hCell hLowCell
  let E := originalNodeKeyTapeEquiv (v := v) node member tr
  let B := P.fullNodeBankBasis node member
  let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
  let η (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
    P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
  have hChild (u : OriginalNodeUnopenedKeys v) :
      (fun a r => ψ a * η u r) = originalNodeOneBadChildColumn v bad magic (η u) := by
    funext a r
    simp only [ψ,originalNodeOneBadChildColumn,mul_one]
  let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
  let ptr (g : (Fin 14 → RegisterBasis v 3) → P.Passive node member → ℂ) :=
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y
        (P.originalNodeClearWorkingInput node member g) (T.symm (w,r)))
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+sm.1) D)
    P.originalNodeRetiredBellCell node member π cap BF decoded d k φ Q
  change _ = (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
      ptr (fun a r => ψ a * η u r) at hCell
  simp only [hChild] at hCell
  let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn)
    (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j).1
  let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn)
    (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j).2
  let pass := bellPairHistoryPasses v 11 π e f
  have hScaled := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => cardB⁻¹ • M) hLowCell
  change cardB⁻¹ • (cardB • _) = cardB⁻¹ • (if pass then _ else 0) at hScaled
  rw [← smul_assoc,smul_eq_mul,inv_mul_cancel₀ hCard,one_smul] at hScaled
  change ((Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
    ptr (originalNodeOneBadChildColumn v bad magic (η u))) = _ at hScaled
  rw [hCell,hScaled]
  by_cases hp : pass
  · have hw : originalNodeOneBadFrontierPass split π cap F bad q syn d := ⟨hWidth,hLow,hp⟩
    simp only [if_pos hp,Finset.smul_sum,originalNodeOneBadFrontierWeight,if_pos hw,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro t _
    simp only [← smul_assoc,smul_eq_mul,cardB,← Complex.ofReal_natCast,← Complex.ofReal_inv]
    congr 1
    ring
  · have hw : ¬ originalNodeOneBadFrontierPass split π cap F bad q syn d := fun h => hp h.2.2
    simp only [if_neg hp,smul_zero,originalNodeOneBadFrontierWeight,if_neg hw,Complex.ofReal_zero,
      zero_smul,Finset.sum_const_zero]

/-- The clean original Bell response on a fixed ciphertext chart
carries the exact independently padded outside state. -/
theorem originalNodeOutsideBellSlice_clean {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : Mask v)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ)
    (s : SynWord v) (syn : SyndromeRegisters (Pad (Positions v))) (hs : s ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out) :
    let BF := originalNodeFieldSuffix F 143
    let sm := nativeOriginalSyndromeMaskEquiv v syn
    let C := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (C*Sᴴ) (F.raw 141) sm
    let Q := originalDecoderDirectOuter cap BF π decoded d ((J*H)*Wᴴ)
    let R := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let ψ (a : Fin 14 → RegisterBasis v 3) :=
      originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) a ()
    P.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (s+sm.1)
      decoded d records tail Q k ψ out =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ t : SyndromeRetiredBank v,
        (↑(originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y t decoded) : ℂ) •
            P.originalNodeOutsideParentRow node member split tr records tail (Q*R) i l
              (authenticatedMagicColumn π k) out := by
  intro BF sm C S W J H Q R ψ
  have hFixed := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G π cap F decoded sm d
  have hCell := P.originalNodeOutsideBellSlice_eq_cellMean node member
    split tr π cap BF raw b q y (s+sm.1) decoded d records tail Q hFixed k ψ opened order out hOut
  let cardB : ℂ := (Fintype.card (Fin 11 → BellWord v) : ℂ)
  have hCard : cardB ≠ 0 := by dsimp only [cardB]; exact_mod_cast Fintype.card_ne_zero
  have hLowCell := P.originalNodeOneBadLowBellOutside_mean node member split tr
    records tail π cap F decoded raw b bad q y aux magic s syn hs d k G hWidth hLow opened order out hOut
  dsimp only at hCell hLowCell
  let E := originalNodeKeyTapeEquiv (v := v) node member tr
  let B := P.fullNodeBankBasis node member
  let η (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
    P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
  have hChild (u : OriginalNodeUnopenedKeys v) :
      (fun a r => ψ a * η u r) = originalNodeOneBadChildColumn v bad magic (η u) := by
    funext a r
    simp only [ψ,originalNodeOneBadChildColumn,mul_one]
  let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
  let ptr (g : (Fin 14 → RegisterBasis v 3) → P.Passive node member → ℂ) :=
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y
        (P.originalNodeClearWorkingInput node member g) (T.symm (w,r)))
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+sm.1) D)
    P.originalNodeRetiredBellCell node member π cap BF decoded d k φ Q
  change _ = (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
      ptr (fun a r => ψ a * η u r) at hCell
  simp only [hChild] at hCell
  let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn)
    (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j).1
  let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn)
    (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j).2
  let pass := bellPairHistoryPasses v 11 π e f
  have hScaled := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => cardB⁻¹ • M) hLowCell
  change cardB⁻¹ • (cardB • _) = cardB⁻¹ • (if pass then _ else 0) at hScaled
  rw [← smul_assoc,smul_eq_mul,inv_mul_cancel₀ hCard,one_smul] at hScaled
  change ((Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
    ptr (originalNodeOneBadChildColumn v bad magic (η u))) = _ at hScaled
  rw [hCell,hScaled]
  by_cases hp : pass
  · have hw : originalNodeOneBadFrontierPass split π cap F bad q syn d := ⟨hWidth,hLow,hp⟩
    simp only [if_pos hp,Finset.smul_sum,originalNodeOneBadFrontierWeight,if_pos hw,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro t _
    simp only [← smul_assoc,smul_eq_mul,cardB,← Complex.ofReal_natCast,← Complex.ofReal_inv]
    congr 1
    ring
  · have hw : ¬ originalNodeOneBadFrontierPass split π cap F bad q syn d := fun h => hp h.2.2
    simp only [if_neg hp,smul_zero,originalNodeOneBadFrontierWeight,if_neg hw,Complex.ofReal_zero,
      zero_smul,Finset.sum_const_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


