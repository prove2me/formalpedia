-- Prove2me | Definitions.hex_e3.hex_6b.Def_CVQC_CCZ_c77108addd
-- name    : CVQC_CCZ_c77108addd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:19:45.23034+00:00
-- url     : https://prove2.me/theorems/e36bd50e-f370-5305-848e-bb3e291e754c
-- title:
--   CCZ Native Original Frontier Bell Row
-- statement:
--   - **CCZ Native Original Frontier Bell Row.** A complete compatible clear Bell row of the original CCZ node, including the literal original use and syndrome rows before it.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierBellRow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierBellRow.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierBellRow.lean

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

import Definitions.hex_99.hex_c7.Def_CVQC_CCZ_5ad98ef53b
import Definitions.hex_bf.hex_28.Def_CVQC_CCZ_dc3dedecf7
import Definitions.hex_29.hex_d4.Def_CVQC_CCZ_1b746fc26d



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Lower := SyndromeRetiredBank
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- A complete compatible clear Bell row of the original CCZ node,
including the literal original use and syndrome rows before it. -/
noncomputable def originalNodeFrontierClearBellRow {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : NativeMeasuredWord (36*(3*7^v)))
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) (z : OriginalDecoderLabelOutcomes π cap F decoded)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (c : P.Passive node member → ℂ) :
    P.Ret node member → ℂ :=
  let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
  let ξ := P.originalNodeClearWorkingInput node member (fun u r => ψ u * c r)
  let D := P.originalNodeArbitraryDecoderData node member split tr
    (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
  let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π s D)
  originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d) φ z

/-- The original retired-report ciphertext residual at a complete
Bell row, with both originally discarded report bases exposed. -/
noncomputable def originalNodeFrontierBellOuter {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Use v)
    (Q : Matrix (Qubits n) (P.Ret node member) ℂ) (i : Inactive v) (l : Lower v) :
    Matrix (Qubits n) (RegisterBasis v 3 × P.Passive node member) ℂ :=
  let E := originalDecoderActiveBasis v (P.Ext node member)
  let L := P.originalDecoderActiveLowerBasis node member
  let H := discardedResourceResidual (Q.submatrix id E.symm) i
  P.originalNodeRetiredParentOperator node member split tr raw (discardedResourceResidual (H.submatrix id L.symm) l)

/-- A retained parent on the next original frontier, with the
normalized unopened packet basis absorbed into its ciphertext map. -/
noncomputable def originalNodeFrontierParentRow {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (i : Inactive v) (l : Lower v) (parent : RegisterBasis v 3 → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ external : QState ambient) : Matrix (Qubits n) (Qubits n) ℂ :=
  let K := P.originalNodeFrontierBellOuter node member split tr records Q i l
  let M := P.originalNodeRetiredParentAmbient node member split tr (records,tail,i,l) K
  let D (a : Alt v) := P.originalNodeRetiredParentInactiveDiagonal node member split tr (records,tail,i,l)
    (normalizedBasisForFrontier a)
  let next := Function.update column (.inr node) parent
  let state := P.originalArbitraryFrontier member gates reports hDigits hSlots next (done ++ [node]) future ρ external
  ∑ a : Alt v, amplitudeDensity ((M * D a) *ᵥ state)

/-- One pure complete original arbitrary Bell history, averaged over
the untouched alternates, is exactly a family of original next-cut
frontier columns. Each ciphertext operator retains the actual retired
report coordinates. -/
theorem originalNodeFrontierBellRow_mean {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : NativeMeasuredWord (36*(3*7^v)))
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) (z : OriginalDecoderLabelOutcomes π cap F decoded)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (i j : Inactive v) (l t : Lower v) (k : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let C := P.originalNodeRetiredParentChart node member split tr
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let c (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let parent := packetBankPadMatrix π k *ᵥ originalNodeArbitraryLocalParent split tr π cap F raw b q y s decoded d z ψ j t
    let K := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let row (u : OriginalNodeUnopenedKeys v) :=
      P.originalNodeFrontierClearBellRow node member split tr π cap F raw b q y s decoded d z ψ (c u)
    let φ (u : OriginalNodeUnopenedKeys v) (x : RegisterBasis v 3 × P.Passive node member) :=
      P.originalNodeDoubleRetiredClearColumn node member π decoded k (row u) j t (C.symm (x,records))
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ •
      (∑ u : OriginalNodeUnopenedKeys v, amplitudeDensity (K *ᵥ φ u)) =
      P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail Q i l parent
        column done future ρ external := by
  intro E B C out c parent K row φ
  have hφ (u : OriginalNodeUnopenedKeys v) :
      φ u = fun x => parent x.1 * c u x.2 := by
    funext x
    unfold φ row originalNodeFrontierClearBellRow
    have h := P.originalNodeArbitraryDoubleRetired_factor node member split tr π cap F raw b q y s
      decoded d z ψ (c u) k j t (C.symm (x,records))
    dsimp only at h
    have hParent : (C.symm (x,records)).1 = x.1 := rfl
    have hPassive : (P.originalNodeParentReferenceEquiv node member split tr (C.symm (x,records)).2).2 = x.2 :=
      congrArg (Prod.snd : Use v × P.Passive node member → _) ((P.originalNodeParentReferenceEquiv node member split tr).apply_symm_apply _)
    exact h.trans (by rw [hParent,hPassive])
  simp only [hφ]
  exact (P.originalArbitraryFrontier_unopenedParent_mean node member gates reports hDigits hSlots
    split tr (records,tail,i,l) K π opened order column parent hOrder ρ external hρ hExt).2

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


