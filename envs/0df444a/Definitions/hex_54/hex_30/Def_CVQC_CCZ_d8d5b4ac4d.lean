-- Prove2me | Definitions.hex_54.hex_30.Def_CVQC_CCZ_d8d5b4ac4d
-- name    : CVQC_CCZ_d8d5b4ac4d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:41:13.696698+00:00
-- url     : https://prove2.me/theorems/5430f9ec-bbd2-5885-8604-7a4bf411f228
-- title:
--   CCZ Native Original One Bad Tail Cell
-- statement:
--   - **CCZ Native Original One Bad Tail Cell.** The exact original low one-bad tail cell takes the physical 140-use and syndrome amplitudes to a clean parent on the surviving physical decoder chart. The full raw history supplies the common outer map.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadTailCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadTailCell.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadTailCell.lean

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

import Definitions.hex_68.hex_4c.Def_CVQC_CCZ_e99986e5dd
import Definitions.hex_ce.hex_d7.Def_CVQC_CCZ_c51c84f76f



set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 6300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Count := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Count
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Count

/-- The exact original low one-bad tail cell takes the physical 140-use
and syndrome amplitudes to a clean parent on the surviving physical
decoder chart. The full raw history supplies the common outer map. -/
theorem originalNodeOneBadTailCell_original {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Fin 14 → UseBankReports v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : Mask v)
    (y : Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ) (η : P.Passive node member → ℂ)
    (s : Syn v) (syn : SyndromeRegisters (Pad (Positions v))) (hs : s ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr Count (P.Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none) :
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let BF := originalNodeFieldSuffix F 143
    let sm := nativeOriginalSyndromeMaskEquiv v syn
    let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) sm
    let Q : Matrix (Qubits n) (P.Ret node member) ℂ := originalDecoderDirectOuter cap BF π decoded d ((J*H)*Wᴴ)
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+sm.1) D)
    let A := originalDecoderActiveBasis v (P.Ext node member)
    let L := P.originalDecoderActiveLowerBasis node member
    let H₀ (i : Inactive v) := discardedResourceResidual (Q.submatrix id A.symm) i
    let H₁ (i : Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H₀ i).submatrix id L.symm) l
    let M (i : Inactive v) := originalDecoderReconstructedResidual bad syn Q i
    let M' (i : Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((M i).submatrix id L.symm) l
    let K (i : Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeRetiredParentOperator node member split tr records (M' i l)
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap BF π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let a (r : Y) := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ r
    let σ (r : Y) := P.originalDecoderNativeActiveRow node member π decoded k (a r)
    let τ (r : Y) := traceExtracted ((σ r).submatrix L.symm L.symm)
    let bell (j : Fin 11) := originalDecoderClippedBell v cap (BF.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let c := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn
    (Fintype.card (Fin 11 → Word v) : ℂ) • ∑ r : Y, ∑ i : Inactive v,
      ∑ l : SyndromeRetiredBank v, H₁ i l * τ r * (H₁ i l)ᴴ =
    if bellPairHistoryPasses v 11 π e f then
      (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
        ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
          amplitudeDensity (c (fun i j => x (i,j)) • (K i l *ᵥ originalDecoderLiveMagicColumn π k η))
    else 0 := by
  intro G' S W J BF sm H Q T ξ D φ A L H₀ H₁ M M' K m path w test Y a σ τ bell pads e f old c
  have hUse (i : NativeUseOtherInvocations bad) : nativeUseLayerLocallyLow v i 0 Count q :=
    firstOneBadHighRead_none_locallyLow v split bad i i.2 q syn pads hLow
  have hBell := P.originalNodeOneBadBellInput_rows node member split tr π raw b bad q y hUse aux magic η s syn hs
  dsimp only at hBell
  let η' (r : P.Ext node member) :=
    c (P.originalUseDecoderLowerBank node member r) * η (P.originalNodeDecoderPassiveSpectators node member split tr r)
  have hφ : φ = originalDecoderReconstructedRows π bad syn η' := by
    refine hBell.trans ?_
    apply congrArg (originalDecoderReconstructedRows π bad syn)
    funext r
    unfold η' c originalNodeOneBadBellScalar
    dsimp only
    simp only [mul_assoc]
  have hEffective : effectiveDecoderLowWeight v bad syn pads :=
    firstOneBadHighRead_none_effectiveDecoderLowWeight v split bad (nativeUseLayerTapeTable v q) syn pads hLow
  have hG := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G π cap F decoded sm d
  dsimp only at hG
  have hCell := P.originalNodeRetiredDecoderCell_clean node member split tr records π cap BF decoded d bad syn k c η
    Q hG hWidth hEffective
  dsimp only at hCell
  let mass (ψ : (Fin 11 → BellRecord v) → P.Ret node member → ℂ) :=
    (Fintype.card (Fin 11 → Word v) : ℂ) • ∑ r : Y,
      let α := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) ψ r
      let β := P.originalDecoderNativeActiveRow node member π decoded k α
      let ρ := traceExtracted (β.submatrix L.symm L.symm)
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, H₁ i l * ρ * (H₁ i l)ᴴ
  change mass φ = _
  change mass (originalDecoderReconstructedRows π bad syn η') = _ at hCell
  rw [hφ]
  refine hCell.trans ?_
  dsimp only [e,f,pads]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


