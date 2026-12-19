-- Prove2me | Definitions.hex_6d.hex_ed.Def_CVQC_CCZ_638edad8c3
-- name    : CVQC_CCZ_638edad8c3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:49:25.387834+00:00
-- url     : https://prove2.me/theorems/6deda9ed-ab8b-5ce0-a14f-1bf30c8b3324
-- title:
--   CCZ Native Original Physical Clean Slice
-- statement:
--   - **CCZ Native Original Physical Clean Slice.** The clean coefficient specializes to the same common compressed native operator, physical raw word and Fourier histories of the actual node expansion.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPhysicalCleanSlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPhysicalCleanSlice.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPhysicalCleanSlice.lean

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

import Definitions.hex_bd.hex_da.Def_CVQC_CCZ_2d1421d5cf
import Definitions.hex_4d.hex_4a.Def_CVQC_CCZ_ab4b698dc2
import Definitions.hex_39.hex_59.Def_CVQC_CCZ_67a31798a3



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
attribute [local irreducible] originalNodeCompressedCiphertextOperator NativePacketReadPath.fixedDirectPauliOperator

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

/-- The clean coefficient specializes to the same common compressed native
operator, physical raw word and Fourier histories of the actual node expansion. -/
theorem originalNodePhysicalBellSlice_clean {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : Mask v)
    (y : Outcomes v split tr π (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) b)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ)
    (s : SynWord v × SynWord v) (w : SynWord v) (hw : w ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d G
    let R := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let ψ (a : Fin 14 → RegisterBasis v 3) := originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) a ()
    P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap BF raw b q y (w+s.1)
      decoded d records (originalPlacedTailReports v cap F) Q k ψ column done future ρ external =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ t : SyndromeRetiredBank v,
        (↑(originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic w b y t decoded) : ℂ) •
            P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records
              (originalPlacedTailReports v cap F) (Q*R) i l (authenticatedMagicColumn π k) column done future ρ external := by
  intro raw records BF syn Q R ψ
  let I := originalNodeFieldSuffix F 1
  let K : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ :=
    (nativeCCZOriginalLayerReadPath cap I π split tr b).fixedDirectPauliOperator
      (C := fun i => NativeUseLayerRegister v split tr i (P.Load node member))
      (nativeUseLayerPrepareAt v split tr) 0 N q G
  let O := P.originalNodeUseTerminalOuter node member split tr records K
  let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  have hd : nativeOriginalSyndromeMaskEquiv v syn = s := (nativeOriginalSyndromeMaskEquiv v).apply_symm_apply s
  have hc := P.originalNodeFrontierBellSlice_clean node member gates reports hDigits hSlots split tr records
    (originalPlacedTailReports v cap F) π cap F decoded raw b bad q y aux magic w syn hw d k K hWidth hLow
    opened order column hOrder ρ external hρ hExt
  dsimp only at hc
  rw [hd] at hc
  let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
    (O*Sᴴ) (F.raw 141) s
  have hQ : originalDecoderDirectOuter cap BF π decoded d ((J*H)*(P.originalDecoderFullSyndromePrepare node member)ᴴ) = Q :=
    P.originalNodeCompressedCiphertextOperator_of_guards node member split tr π b decoded cap F q s d G
  rw [hQ] at hc
  exact hc

/-- The clean original Bell response on a fixed ciphertext chart
carries the exact independently padded outside state. -/
theorem originalNodePhysicalOutsideBellSlice_clean {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : Mask v)
    (y : Outcomes v split tr π (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) b)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ)
    (s : SynWord v × SynWord v) (w : SynWord v) (hw : w ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr 0 (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d G
    let R := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let ψ (a : Fin 14 → RegisterBasis v 3) := originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) a ()
    P.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
      decoded d records (originalPlacedTailReports v cap F) Q k ψ out =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ t : SyndromeRetiredBank v,
        (↑(originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic w b y t decoded) : ℂ) •
            P.originalNodeOutsideParentRow node member split tr records
              (originalPlacedTailReports v cap F) (Q*R) i l (authenticatedMagicColumn π k) out := by
  intro raw records BF syn Q R ψ
  let I := originalNodeFieldSuffix F 1
  let K : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.Load node member)) ℂ :=
    (nativeCCZOriginalLayerReadPath cap I π split tr b).fixedDirectPauliOperator
      (C := fun i => NativeUseLayerRegister v split tr i (P.Load node member))
      (nativeUseLayerPrepareAt v split tr) 0 N q G
  let O := P.originalNodeUseTerminalOuter node member split tr records K
  let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  have hd : nativeOriginalSyndromeMaskEquiv v syn = s := (nativeOriginalSyndromeMaskEquiv v).apply_symm_apply s
  have hc := P.originalNodeOutsideBellSlice_clean node member split tr records
    (originalPlacedTailReports v cap F) π cap F decoded raw b bad q y aux magic w syn hw d k K hWidth hLow
    opened order out hOut
  dsimp only at hc
  rw [hd] at hc
  let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
    (O*Sᴴ) (F.raw 141) s
  have hQ : originalDecoderDirectOuter cap BF π decoded d ((J*H)*(P.originalDecoderFullSyndromePrepare node member)ᴴ) = Q :=
    P.originalNodeCompressedCiphertextOperator_of_guards node member split tr π b decoded cap F q s d G
  rw [hQ] at hc
  exact hc

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


