-- Prove2me | Definitions.hex_10.hex_b8.Def_CVQC_CCZ_8fd776ec03
-- name    : CVQC_CCZ_8fd776ec03
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:54:57.895745+00:00
-- url     : https://prove2.me/theorems/10b8e641-e5ef-5867-b2a6-b8586e030aa3
-- title:
--   CCZ Native Prepared Node Weight
-- statement:
--   - **CCZ Native Prepared Node Weight.** Every original four-ary root column used by the CCZ tree has unit mass at its replayed key, also after its literal two-member dressing.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativePreparedNodeWeight](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePreparedNodeWeight.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePreparedNodeWeight.lean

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

import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_21.hex_bd.Def_CVQC_CCZ_f99fb23cdd



set_option autoImplicit false
set_option maxRecDepth 13500
set_option maxHeartbeats 3750000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section
private abbrev Word (w : ℕ) := Fin w → ZMod 2

private theorem replayedWordPad_weight {w : ℕ} (q : Word w × Word w) (ψ : Word w → ℂ) :
    vectorWeight (wordPadMatrix q *ᵥ ψ) = vectorWeight ψ := by
  have hn (z : ZMod 2) : ‖PauliBinary.sign z‖ = 1 := by
    obtain h | h := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z
    all_goals simp [h]
  simp only [vectorWeight,wordPadMatrix_apply,norm_mul,hn,one_mul]
  exact Equiv.sum_comp (Equiv.addRight q.1) (fun x => ‖ψ x‖ ^ 2)

private theorem terminalPullback_involutive (v : ℕ) {n : ℕ} (h : PreparationTreeKind.cnotPair.resourceRows v = n) :
    Function.Involutive (FourRosterReplay.terminalPullback v h) := by
  cases h
  let L := gadgetTerminalLayer v
  intro x
  funext j
  have hz (a : ZMod 2) : a+a = 0 := (by decide : ∀ a : ZMod 2, a+a = 0) a
  change L.pullback (L.pullback x) j = _
  by_cases h : L.target j = true
  · have hs := L.separation j h
    simp [CNOTLayer.pullback,h,hs,add_assoc,hz]
  · simp [CNOTLayer.pullback,h]

/-- Every original four-ary root column used by the CCZ tree has unit
mass at its replayed key, also after its literal two-member dressing. -/
theorem preparedRosterLeaf_weight {v depth bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes keys)
    (j : Fin jobs.length) (l : Fin (jobs[j].realCopies depth)) :
    vectorWeight (R.preparedLeaf j l) = 1 := by
  unfold FourRosterReplay.preparedLeaf
  dsimp only
  split
  · rename_i h
    let pad := distillationReplayKey ((jobs[j]).distillationOrientation v) (R.originalLeafPads j)
      (if jobs[j] = .ccz then l.val else 0) (if jobs[j] = .ccz then 0 else depth)
    let ψ := wordPadMatrix pad *ᵥ (jobs[j]).plainResourceColumn v (R.originalJobSecret j) π
    let e := (terminalPullback_involutive v (congrArg (fun z => z.resourceRows v) h.symm)).toPerm
      (FourRosterReplay.terminalPullback v (congrArg (fun z => z.resourceRows v) h.symm))
    change (∑ u, ‖ψ (e u)‖^2) = 1
    exact (Equiv.sum_comp e (fun u => ‖ψ u‖^2)).trans ((replayedWordPad_weight pad _).trans
      ((jobs[j]).plainResourceColumn_weight v (R.originalJobSecret j) π))
  · exact (replayedWordPad_weight _ _).trans ((jobs[j]).plainResourceColumn_weight v (R.originalJobSecret j) π)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private def preparedAuxWordEquiv (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
    RegisterBasis v a.kind.logicalWires ≃ Word ((cczGlobalJobs depth before after)[(auxRoot (before := before) (after := after) node a).1].resourceRows v) :=
  let h := congrArg (fun k => k.resourceRows v) (auxJob_kind (before := before) (after := after) node a).symm
  ((a.kind.resourceReportEquiv v).symm.trans
    (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool))).trans (PauliBinary.bitsEquiv _).symm

private theorem preparedAuxWordEquiv_placed (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (a : CCZPreparedAuxJob) (x : Qubits ambient) :
    let addr := auxRoot (before := before) (after := after) node a
    preparedAuxWordEquiv (v := v) (before := before) (after := after) node a
      ((P.nativeNodePreparedBasis node m x).1 (.inr a)) =
      (PauliBinary.bitsEquiv _).symm (fun j => x (P.globalRosterWires ⟨addr.1,addr.2,j⟩)) := by
  intro addr
  have hw : a.kind.resourceReportEquiv v (P.auxRootWord node a x) = (P.nativeNodePreparedBasis node m x).1 (.inr a) := by
    funext r p
    rw [P.nativeNodePreparedBasis_aux node m x a r]
    change packetBit (P.auxRootWord node a x (a.kind.flattenedResource v (r,p))) =
      packetBit (x (P.place (.inr (node,a.nodePacket r),finProdFinEquiv p)))
    rw [P.auxRootWord_packet node a r p x]
  rw [← hw]
  unfold preparedAuxWordEquiv
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

private def originalNodePreparedAuxKet (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) (x : RegisterBasis v a.kind.logicalWires) : ℂ :=
  let F := P.fourRosterReplay gates reports hDigits hSlots
  let addr := auxRoot (before := before) (after := after) node a
  F.preparedLeaf addr.1 addr.2 (preparedAuxWordEquiv node a x)

private theorem originalNodePreparedAuxKet_weight (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
    (∑ x, ‖P.originalNodePreparedAuxKet gates reports hDigits hSlots node a x‖^2) = 1 := by
  let F := P.fourRosterReplay gates reports hDigits hSlots
  let addr := auxRoot (before := before) (after := after) node a
  let e := preparedAuxWordEquiv (v := v) (before := before) (after := after) node a
  change (∑ x, (fun y => ‖F.preparedLeaf addr.1 addr.2 y‖^2) (e x)) = 1
  exact (Equiv.sum_comp e _).trans (preparedRosterLeaf_weight F addr.1 addr.2)

private theorem originalNodePreparedAuxKet_placed (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (m : CCZPublicMembers depth) (a : CCZPreparedAuxJob) (x : Qubits ambient) :
    P.originalNodePreparedAuxKet gates reports hDigits hSlots node a ((P.nativeNodePreparedBasis node m x).1 (.inr a)) =
      P.auxRootColumn gates reports hDigits hSlots node a x := by
  unfold originalNodePreparedAuxKet auxRootColumn forestColumn
  dsimp only
  rw [P.preparedAuxWordEquiv_placed node m a x]
  rfl

/-- The original prepared data and 271 auxiliary resources have unit
tensor mass, so a node's incoming state has exactly its outside
reference weight. All amplitudes use the actual selected Four records. -/
theorem originalPreparedNodeInput_weight (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (m : CCZPublicMembers depth) (π : Equiv.Perm (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (η : P.HonestOutsideNode node m → ℂ) :
    let input : QState ambient := fun x =>
      (∏ i : Fin 14, authenticatedMagicColumn π (child i) (fun r => P.decoderPacketReport x (node.childPacket m i r))) *
      ((∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x) * η (P.outsideNodeWord node m x))
    bornWeight input =
      ∑ r : AmbientPacketReference (P.fullBankPlace node m), ‖η (P.fullBankOutside node m r)‖^2 := by
  intro input
  let E := P.nativeNodePreparedBasis node m
  let f (a : NativeNodePreparedFactor) : RegisterBasis v a.kind.logicalWires → ℂ :=
    match a with
    | .inl i => authenticatedMagicColumn π (child i)
    | .inr a => P.originalNodePreparedAuxKet gates reports hDigits hSlots node a
  let outside := η ∘ P.fullBankOutside node m
  have hNorm (a : NativeNodePreparedFactor) : ∑ b, ‖f a b‖^2 = 1 := by
    rcases a with i | a
    · exact authenticatedMagicColumn_weight π (child i)
    · exact P.originalNodePreparedAuxKet_weight gates reports hDigits hSlots node a
  have hPoint (x : Qubits ambient) : input x = (∏ a, f a ((E x).1 a)) * outside (E x).2 := by
    rw [Fintype.prod_sum_type]
    have hOut : outside (E x).2 = η (P.outsideNodeWord node m x) := by
      change η (P.fullBankOutside node m (ambientPacketBasis (P.fullBankPlace node m) x).2) = _
      apply congrArg η
      funext j
      exact ambientPacketBasis_unused (P.fullBankPlace node m) x _
    rw [hOut]
    have hAux (a : CCZPreparedAuxJob) :
        f (.inr a) ((E x).1 (.inr a)) = P.auxRootColumn gates reports hDigits hSlots node a x :=
      P.originalNodePreparedAuxKet_placed gates reports hDigits hSlots node m a x
    have hChild (i : Fin 14) :
        f (.inl i) ((E x).1 (.inl i)) = authenticatedMagicColumn π (child i)
          (fun r => P.decoderPacketReport x (node.childPacket m i r)) :=
      congrArg (authenticatedMagicColumn π (child i)) (funext (P.nativeNodePreparedBasis_child node m x i))
    simp only [hAux,hChild,input,mul_assoc]
  unfold bornWeight
  simp only [hPoint]
  let mass (p : (∀ a : NativeNodePreparedFactor, RegisterBasis v a.kind.logicalWires) ×
      AmbientPacketReference (P.fullBankPlace node m)) := ‖(∏ a, f a (p.1 a)) * outside p.2‖^2
  change (∑ x, mass (E x)) = _
  rw [Equiv.sum_comp,Fintype.sum_prod_type]
  unfold mass
  simp only [norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.mul_sum,← Finset.sum_mul]
  have hf := (Fintype.prod_sum (fun a b => ‖f a b‖^2)).symm
  rw [hf]
  simp only [hNorm,Finset.prod_const_one,one_mul]
  rfl

/-- Identify the honest analytic node input with the actual fourteen
retained child columns and all original prepared auxiliary jobs. -/
theorem originalNodeReplayInput_eq (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (m : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (decoded : Fin 14 → UseDecodedRecord)
    (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (c : ℂ)
    (η : P.HonestOutsideNode node m → ℂ) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let order (i : Fin 14) (g : Fin 3) :=
      P.auxOriginalOrder gates reports hDigits hSlots node (.inr (.inr (.inr (finProdFinEquiv (i,g)))))
    ∀ (hUse : ∀ i, OriginalUseDecoded split tr π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i))
      (hMember : ∀ i, m node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
      (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates
          (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node m split tr π K child decoded)))) 11 = some (final,c)),
    let R := originalNodeReplay node m split tr π K child decoded order raw.1 raw.2.1 raw.2.2 final c
      (fun i => by rw [originalNodeUsePads,hMember]; exact hUse i) hMember hDecoder
    P.honestPlacedNodeInput node m split tr π R η =
      fun x =>
        (∏ i : Fin 14, authenticatedMagicColumn π (child i) (fun r => P.decoderPacketReport x (node.childPacket m i r))) *
        ((∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x) * η (P.outsideNodeWord node m x)) := by
  intro π K order hUse hMember hDecoder R
  let useWitness (i : Fin 14) : let p := originalNodeUsePads node m tr K child i
      decodeNativeUse split tr π (originalNativeUseAux p) (originalNativeUseKeys p) (useBankRawRecord (raw.1 i)) =
        some (decoded i) := by
    dsimp only
    rw [originalNodeUsePads,hMember]
    exact hUse i
  funext x
  rw [P.honestPlacedNodeInput_factors]
  have hFresh := P.originalNodeReplay_fresh node m split tr π K child decoded order raw.1 raw.2.1 raw.2.2
    final c useWitness hMember hDecoder x
  change P.honestPlacedNodeFresh node m split tr π R x = _ at hFresh
  have hProduct := P.auxRootProduct_eq_postFour gates reports hDigits hSlots node x
  rw [hFresh,← hProduct]
  apply congrArg (fun t => t * _)
  apply Finset.prod_congr rfl
  intro i _
  unfold childInitialColumn
  rw [originalNodeReplay_child node m split tr π K child decoded order raw.1 raw.2.1 raw.2.2
    final c useWitness hMember hDecoder i]

end CCZGlobalPreparationLayout

end
end QSampVerif.TriorthogonalCCZ


