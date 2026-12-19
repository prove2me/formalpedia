-- Prove2me | Definitions.hex_c7.hex_12.Def_CVQC_CCZ_e315d569bd
-- name    : CVQC_CCZ_e315d569bd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:42:19.84898+00:00
-- url     : https://prove2.me/theorems/c712cd18-1f22-501a-887b-f69f825f5b38
-- title:
--   CCZ Native Original Clean Frontier
-- statement:
--   - **CCZ Native Original Clean Frontier.** For a low one-bad original node cell, averaging the original unopened alternates produces the exact authenticated parent on the next physical frontier with its actual retained pad and scalar weight.
--   - **CCZ Native Original Clean Frontier Weight.** The original low decoder gate on one complete physical CCZ-node reply and Pauli record.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalCleanFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanFrontier.lean), [Lem_QSampVerif_CCZNativeOriginalCleanFrontierWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanFrontierWeight.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanFrontier.lean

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

import Definitions.hex_6f.hex_60.Def_CVQC_CCZ_2682717d55
import Definitions.hex_e3.hex_6b.Def_CVQC_CCZ_c77108addd
import Definitions.hex_54.hex_30.Def_CVQC_CCZ_d8d5b4ac4d
import Definitions.hex_80.hex_3d.Def_CVQC_CCZ_190df3c5b1
import Definitions.hex_81.hex_b5.Def_CVQC_CCZ_d3085255b0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCleanFrontier


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_N := 14*10
private abbrev cvqcPrivate1_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate1_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate1_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate1_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate1_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate1_Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate1_Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev cvqcPrivate1_SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_BellWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev cvqcPrivate1_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 cvqcPrivate1_N
private abbrev cvqcPrivate1_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 cvqcPrivate1_N

private noncomputable def cvqcPrivate1_originalKeyMean {I A : Type*} [Fintype I] (f : I → Matrix A A ℂ) : Matrix A A ℂ :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, f i

private theorem cvqcPrivate1_originalKeyMean_sum {I J A : Type*} [Fintype I] (s : Finset J) (f : I → J → Matrix A A ℂ) :
    cvqcPrivate1_originalKeyMean (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, cvqcPrivate1_originalKeyMean (fun i => f i j) := by
  simp only [cvqcPrivate1_originalKeyMean,Finset.smul_sum]
  exact Finset.sum_comm

private theorem cvqcPrivate1_originalKeyMean_smul {I A : Type*} [Fintype I] (f : I → Matrix A A ℂ) (a : ℂ) :
    cvqcPrivate1_originalKeyMean (fun i => a • f i) = a • cvqcPrivate1_originalKeyMean f := by
  rw [cvqcPrivate1_originalKeyMean,cvqcPrivate1_originalKeyMean,← Finset.smul_sum,smul_comm]

private theorem cvqcPrivate1_originalKeyMean_zero {I A : Type*} [Fintype I] :
    cvqcPrivate1_originalKeyMean (fun _ : I => (0 : Matrix A A ℂ)) = 0 := by
  simp [cvqcPrivate1_originalKeyMean]

private theorem cvqcPrivate1_ketDensity_smul {A : Type*} (c : ℂ) (x : A → ℂ) :
    amplitudeDensity (c • x) = (↑(‖c‖ ^ 2) : ℂ) • amplitudeDensity x := by
  ext a b
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul,
    Matrix.smul_apply]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def]
  ring

/-- For a low one-bad original node cell, averaging the original
unopened alternates produces the exact authenticated parent on the
next physical frontier with its actual retained pad and scalar weight. -/
theorem originalNodeOneBadLowBellFrontier_mean {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : cvqcPrivate1_Use v) (tail : cvqcPrivate1_Tail v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : cvqcPrivate1_Mask v)
    (y : cvqcPrivate1_Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ)
    (s : cvqcPrivate1_SynWord v) (syn : SyndromeRegisters (Pad (Positions v))) (hs : s ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr cvqcPrivate1_N (P.cvqcPrivate1_Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let η (u : OriginalNodeUnopenedKeys v) (r : P.cvqcPrivate1_Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let BF := originalNodeFieldSuffix F 143
    let sm := nativeOriginalSyndromeMaskEquiv v syn
    let C := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (C*Sᴴ) (F.raw 141) sm
    let Q := originalDecoderDirectOuter cap BF π decoded d ((J*H)*Wᴴ)
    let R := originalDecoderRetainedPauli (Ref := P.cvqcPrivate1_Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let T := nativeUseLayerTerminalEquiv v split tr (P.cvqcPrivate1_Passive node member)
    let ξ u := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic (η u))
    let D u := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y (ξ u) (T.symm (w,r)))
    let φ u := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+sm.1) (D u))
    let c := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let bell (j : Fin 11) := originalDecoderClippedBell v cap (BF.raw j.val)
    let parent : RegisterBasis v 3 → ℂ := authenticatedMagicColumn π k
    (Fintype.card (Fin 11 → cvqcPrivate1_BellWord v) : ℂ) • cvqcPrivate1_originalKeyMean (fun u =>
      P.originalNodeRetiredBellCell node member π cap BF decoded d k (φ u) Q) =
    if bellPairHistoryPasses v 11 π e f then
      (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
      (∑ i : cvqcPrivate1_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
        (↑(‖c (fun i j => x (i,j))‖ ^ 2) : ℂ) •
          P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail (Q*R)
              i l parent column done future ρ external)
    else 0 := by
  intro E B out η BF sm C S W J H Q R T ξ D φ c pads e f old bell parent
  let L := P.originalDecoderActiveLowerBasis node member
  let M (i : cvqcPrivate1_Inactive v) := originalDecoderReconstructedResidual bad syn Q i
  let K (i : cvqcPrivate1_Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeRetiredParentOperator node member split tr records
    (discardedResourceResidual ((M i).submatrix id L.symm) l)
  have hCell (u : OriginalNodeUnopenedKeys v) :
      (Fintype.card (Fin 11 → cvqcPrivate1_BellWord v) : ℂ) •
        P.originalNodeRetiredBellCell node member π cap BF decoded d k (φ u) Q =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
          ∑ i : cvqcPrivate1_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
            amplitudeDensity (c (fun i j => x (i,j)) • (K i l *ᵥ originalDecoderLiveMagicColumn π k (η u)))
      else 0 :=
    P.originalNodeOneBadTailCell_original node member split tr records π cap F decoded raw b bad q y aux magic
      (η u) s syn hs d k G hWidth hLow
  rw [← cvqcPrivate1_originalKeyMean_smul]
  by_cases hb : bellPairHistoryPasses v 11 π e f
  · simp only [hCell,if_pos hb,cvqcPrivate1_originalKeyMean_smul,cvqcPrivate1_originalKeyMean_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    simp only [cvqcPrivate1_ketDensity_smul,cvqcPrivate1_originalKeyMean_smul]
    congr 1
    have hK : K i l = P.originalNodeFrontierBellOuter node member split tr records (Q*R) i l := by
      let contract (H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate1_Ext node member) ℂ) :=
        P.originalNodeRetiredParentOperator node member split tr records
          (discardedResourceResidual (H.submatrix id L.symm) l)
      exact congrArg contract (originalDecoderReconstructedResidual_enumeration
        (P.originalDecoderRetainedBasis_fintype node member) bad syn Q i)
    rw [hK]
    exact (P.originalArbitraryFrontier_unopenedParent_mean node member gates reports hDigits hSlots
      split tr (records,tail,i,l) (P.originalNodeFrontierBellOuter node member split tr records (Q*R) i l)
      π opened order column parent hOrder ρ external hρ hExt).2
  · simp only [hCell,if_neg hb,cvqcPrivate1_originalKeyMean_zero]

/-- The clean original Bell response on a fixed ciphertext chart
carries the exact independently padded outside state. -/
theorem originalNodeOneBadLowBellOutside_mean {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : cvqcPrivate1_Use v) (tail : cvqcPrivate1_Tail v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (bad : Fin 14) (q : cvqcPrivate1_Mask v)
    (y : cvqcPrivate1_Outcomes v split tr π raw b) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (magic : CoordinateTriple v → ℂ)
    (s : cvqcPrivate1_SynWord v) (syn : SyndromeRegisters (Pad (Positions v))) (hs : s ∈ nativeOriginalSyndromeAccept v π)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr cvqcPrivate1_N (P.cvqcPrivate1_Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hLow : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = none)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let η (u : OriginalNodeUnopenedKeys v) (r : P.cvqcPrivate1_Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let BF := originalNodeFieldSuffix F 143
    let sm := nativeOriginalSyndromeMaskEquiv v syn
    let C := P.originalNodeUseTerminalOuter node member split tr records G
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let H := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (C*Sᴴ) (F.raw 141) sm
    let Q := originalDecoderDirectOuter cap BF π decoded d ((J*H)*Wᴴ)
    let R := originalDecoderRetainedPauli (Ref := P.cvqcPrivate1_Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let T := nativeUseLayerTerminalEquiv v split tr (P.cvqcPrivate1_Passive node member)
    let ξ u := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic (η u))
    let D u := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y (ξ u) (T.symm (w,r)))
    let φ u := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+sm.1) (D u))
    let c := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let bell (j : Fin 11) := originalDecoderClippedBell v cap (BF.raw j.val)
    let parent : RegisterBasis v 3 → ℂ := authenticatedMagicColumn π k
    (Fintype.card (Fin 11 → cvqcPrivate1_BellWord v) : ℂ) • cvqcPrivate1_originalKeyMean (fun u =>
      P.originalNodeRetiredBellCell node member π cap BF decoded d k (φ u) Q) =
    if bellPairHistoryPasses v 11 π e f then
      (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
      (∑ i : cvqcPrivate1_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
        (↑(‖c (fun i j => x (i,j))‖ ^ 2) : ℂ) •
          P.originalNodeOutsideParentRow node member split tr records tail (Q*R)
              i l parent out)
    else 0 := by
  intro E B η BF sm C S W J H Q R T ξ D φ c pads e f old bell parent
  let L := P.originalDecoderActiveLowerBasis node member
  let M (i : cvqcPrivate1_Inactive v) := originalDecoderReconstructedResidual bad syn Q i
  let K (i : cvqcPrivate1_Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeRetiredParentOperator node member split tr records
    (discardedResourceResidual ((M i).submatrix id L.symm) l)
  have hCell (u : OriginalNodeUnopenedKeys v) :
      (Fintype.card (Fin 11 → cvqcPrivate1_BellWord v) : ℂ) •
        P.originalNodeRetiredBellCell node member π cap BF decoded d k (φ u) Q =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π old decoded bell) : ℂ) •
          ∑ i : cvqcPrivate1_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
            amplitudeDensity (c (fun i j => x (i,j)) • (K i l *ᵥ originalDecoderLiveMagicColumn π k (η u)))
      else 0 :=
    P.originalNodeOneBadTailCell_original node member split tr records π cap F decoded raw b bad q y aux magic
      (η u) s syn hs d k G hWidth hLow
  rw [← cvqcPrivate1_originalKeyMean_smul]
  by_cases hb : bellPairHistoryPasses v 11 π e f
  · simp only [hCell,if_pos hb,cvqcPrivate1_originalKeyMean_smul,cvqcPrivate1_originalKeyMean_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    simp only [cvqcPrivate1_ketDensity_smul,cvqcPrivate1_originalKeyMean_smul]
    congr 1
    have hK : K i l = P.originalNodeFrontierBellOuter node member split tr records (Q*R) i l := by
      let contract (H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate1_Ext node member) ℂ) :=
        P.originalNodeRetiredParentOperator node member split tr records
          (discardedResourceResidual (H.submatrix id L.symm) l)
      exact congrArg contract (originalDecoderReconstructedResidual_enumeration
        (P.originalDecoderRetainedBasis_fintype node member) bad syn Q i)
    rw [hK]
    exact P.originalNodeUnopenedParent_mean node member split tr (records,tail,i,l) (P.originalNodeFrontierBellOuter node member split tr records (Q*R) i l)
      π opened order parent out hOut
  · simp only [hCell,if_neg hb,cvqcPrivate1_originalKeyMean_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCleanFrontierWeight


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev cvqcPrivate2_N := 14*10
private abbrev cvqcPrivate2_BellWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev cvqcPrivate2_SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate2_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 cvqcPrivate2_N
private abbrev cvqcPrivate2_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 cvqcPrivate2_N

/-- The original low decoder gate on one complete physical CCZ-node reply and Pauli record. -/
def originalNodeOneBadFrontierPass {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : cvqcPrivate2_Mask v) (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v) : Prop :=
  let BF := originalNodeFieldSuffix F 143
  let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
  let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
  let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
  (∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (BF.raw j)).take cap).length) ∧
    firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn pads = none ∧
    bellPairHistoryPasses v 11 π e f

/-- The normalized clean coefficient in the actual original frontier transition with its exact retired clear label. -/
def originalNodeOneBadFrontierWeight {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : cvqcPrivate2_Mask v)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (s : cvqcPrivate2_SynWord v) (b : Fin 14 → UseDecodedRecord) (y : cvqcPrivate2_Outcomes v split tr π raw b)
    (x : SyndromeRetiredBank v) (decoded : Fin 11 → BellLabel) : ℝ :=
  let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
  let report (j : Fin 11) := originalDecoderClippedBell v cap ((originalNodeFieldSuffix F 143).raw j.val)
  let w := (Fintype.card (Fin 11 → cvqcPrivate2_BellWord v) : ℝ)⁻¹ * originalDecoderCleanWeight π old decoded report
  let c := originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn (fun i j => x (i,j))
  if originalNodeOneBadFrontierPass split π cap F bad q syn d then ‖c‖^2 * w else 0

private theorem cvqcPrivate2_originalDecoderCleanWeight_nonneg {v : ℕ} (π : Equiv.Perm (Positions v))
    (old : OriginalDecoderOutsidePads v) (decoded : Fin 11 → BellLabel) (report : Fin 11 → BellRecord v) :
    0 ≤ originalDecoderCleanWeight π old decoded report := by
  unfold originalDecoderCleanWeight
  apply Finset.sum_nonneg
  intro p _
  split
  · unfold acceptedTraceWeight
    split <;> positivity
  · exact le_rfl

/-- Every surviving original decoded refinement carries a nonnegative scalar. -/
theorem originalNodeOneBadFrontierWeight_nonneg {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : cvqcPrivate2_Mask v)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (s : cvqcPrivate2_SynWord v) (b : Fin 14 → UseDecodedRecord) (y : cvqcPrivate2_Outcomes v split tr π raw b)
    (x : SyndromeRetiredBank v) (decoded : Fin 11 → BellLabel) :
    0 ≤ originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y x decoded := by
  unfold originalNodeOneBadFrontierWeight
  dsimp only
  split
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (cvqcPrivate2_originalDecoderCleanWeight_nonneg π _ _ _))
  · exact le_rfl

/-- At a fixed visible original node history, the complete strict clean refinement sum spends at most one.
The retired ciphertext labels, earlier accepted weights and code permutation can be fixed arbitrarily. -/
theorem originalNodeOneBadFrontierWeight_total_le {v n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : cvqcPrivate2_Mask v)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (hMagic : nativePlainMass magic ≤ 1) :
    (∑ s ∈ nativeOriginalSyndromeAccept v π,
      ∑ b : Fin 14 → UseDecodedRecord, ∑ y : cvqcPrivate2_Outcomes v split tr π raw b,
        ∑ x : SyndromeRetiredBank v, ∑ decoded : Fin 11 → BellLabel,
          originalNodeOneBadFrontierWeight split tr π cap F raw bad q syn d magic s b y x decoded) ≤ 1 := by
  by_cases hPass : originalNodeOneBadFrontierPass split π cap F bad q syn d
  · have hRequired := hPass
    obtain ⟨hWidth,hLow,_⟩ := hRequired
    let E : SyndromeRetiredBank v ≃ (Fin 14 → RegisterBasis v 6) := Equiv.curry _ _ _
    let BF := originalNodeFieldSuffix F 143
    have hTotal := originalNodeOneBadLow_cleanWeight_le split tr π cap BF raw bad q syn d magic hMagic hWidth hLow
    simp only [originalNodeOneBadFrontierWeight,if_pos hPass]
    refine le_trans (le_of_eq ?_) hTotal
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let report (j : Fin 11) := originalDecoderClippedBell v cap (BF.raw j.val)
    let cell (l : Fin 14 → RegisterBasis v 6) (decoded : Fin 11 → BellLabel) :=
      ‖originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn l‖^2 *
        ((Fintype.card (Fin 11 → cvqcPrivate2_BellWord v) : ℝ)⁻¹ * originalDecoderCleanWeight π old decoded report)
    exact E.sum_comp (fun l => ∑ decoded, cell l decoded)
  · simp only [originalNodeOneBadFrontierWeight,if_neg hPass,Finset.sum_const_zero,zero_le_one]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


