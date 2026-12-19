-- Prove2me | Definitions.hex_08.hex_f4.Def_CVQC_CCZ_d8cd2bf7af
-- name    : CVQC_CCZ_d8cd2bf7af
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T04:03:07.901751+00:00
-- url     : https://prove2.me/theorems/08f49ba4-00f9-5743-b1aa-3c6681a96d24
-- title:
--   CCZ Strict Forest Word
-- statement:
--   - **CCZ Strict Forest Word.** The injective encoding of each original strict node's complete raw record at its actual shared workspace report width.
--   - **CCZ Literal Report Branch.** Read a checked strict branch at the original protocol's CCZ clock. The terminal callback receives that branch's actual final state and its exact physical projector output.
--   - **CCZ Strict Word From Raw.** Replay a strict raw forest on the original accepted chart. The local models certify the same projected records as the chronological verifier trace.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZStrictForestWord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZStrictForestWord.lean), [Lem_QSampVerif_ProtocolCCZLiteralReportBranch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralReportBranch.lean), [Lem_QSampVerif_ProtocolCCZStrictWordFromRaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZStrictWordFromRaw.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZStrictForestWord.lean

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

import Definitions.hex_f4.hex_c9.Def_CVQC_CCZ_accfd20b70
import Definitions.hex_c1.hex_7f.Def_CVQC_CCZ_a00a69e4a3
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZStrictForestWord


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9400

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

/-- The injective encoding of each original strict node's complete
raw record at its actual shared workspace report width. -/
def originalNodeReportEmbedding {v reports : ℕ}
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Qubits reports) :=
  ⟨fun raw => originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell,
    originalNodePaddedReply_injective hUse hSyndrome hBell⟩

/-- A strict forest word has a complete original verifier trace, with
its literal padded replies and exact physical projector. -/
theorem originalCCZStrictForestWord {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hGates : 195*(3*7^v) ≤ gates) (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (raw : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (final : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → RegisterKeys v 42)
    (scalar : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → ℂ) :
    let chart := R.originalCCZReplayBlock B hJobs
    let aux (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) :=
      (chart j).originalPacketPad (.inr (n,a)) B.keyDigits
    let order (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :=
      R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
    let render := R.literalRenderForestReports (originalNodeReportEmbedding hUse hSyndrome hBell) raw
    (∀ j l r, keys j (.inl l) r = (chart j).originalPacketPad (.inl (l,r)) B.keyDigits) →
    (∀ j n r, keys j (.inr n) r = final j n (firstCandidateAddress r)) →
    (∀ j n, Nonempty (OriginalNodeLiteralInputs n (member j) split tracks R.π (order j n) (aux j n)
      (fun i => keys j (n.childSource i)) (raw j n) (final j n) (scalar j n)
      (originalNodeDecodedCandidates split tracks R.π (order j n) (aux j n) (fun i => keys j (n.childSource i)) (raw j n).1))) →
    ∃ (trace : ℕ → NativeCCZKeyState v) (record : Fin R.horizon → SharedEvalRecord ambient gates reports),
      trace 0 = NativeCCZKeyState.initial ambient R.nodes ∧
      R.OriginalCCZForestFrontier B hJobs member keys R.nodes (trace R.horizon) ∧
      (∀ r : Fin R.horizon, R.advance split tracks r.val (List.ofFn (render r)) (trace r.val) = some (trace (r.val+1))) ∧
      (∀ r : Fin R.horizon, (record r).reply = render r ∧
        R.command split tracks r.val gates reports r.isLt (trace r.val) = evalProgram ambient gates reports (record r).circuit (record r).dataFits) ∧
      ∀ ψ, (List.ofFn record).foldl sharedEvalCoreStep ψ =
        (List.finRange (cczRootJobIndices R.jobs).length).foldl (fun φ j =>
          (cczTreeNodeOrder depth).foldl (fun q n =>
            (chart j).projectPlacedNode n (member j) split tracks (raw j n).1 (raw j n).2.1 (raw j n).2.2 q) φ) ψ := by
  intro chart aux order render hLeaf hKept hLiteralInputs
  obtain ⟨boundary,path,records,hInit,hFinal,hGlue,hRecords⟩ := R.originalCCZStrictForestLedger B hJobs hRoster split tracks
    hGates hUse hSyndrome hBell raw member keys final scalar hLeaf hKept hLiteralInputs
  let flat := (R.literalNodeReplyTable (SharedEvalRecord ambient gates reports)).symm records
  have hFlat (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (k : Fin cczDistillationNodeRounds) :
      flat (finProdFinEquiv (R.literalForestNodeEquiv (j,n),k)) = records (R.literalForestNodeEquiv (j,n)) k :=
    congrFun (congrFun ((R.literalNodeReplyTable _).apply_symm_apply records) _) _
  have hReply (r : Fin R.horizon) : (flat r).reply = render r := by
    obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv : Fin R.nodes × Fin cczDistillationNodeRounds ≃ Fin R.horizon).surjective r
    obtain ⟨⟨j,n⟩,rfl⟩ := R.literalForestNodeEquiv.surjective i
    let pad := originalNodeReportEmbedding hUse hSyndrome hBell
    have hRender := R.literalRenderForestReports_at pad raw j n k
    exact (congrArg SharedEvalRecord.reply (hFlat j n k)).trans (((hRecords j n).1 k).2.1.trans hRender.symm)
  obtain ⟨trace,hStart,hEnd,hCommands⟩ := R.literalPreparedPath B hJobs hRoster split tracks boundary path records hGlue
    (fun j n k => ⟨((hRecords j n).1 k).1,((hRecords j n).1 k).2.2⟩)
  have hDone : R.OriginalCCZForestFrontier B hJobs member keys R.nodes (trace R.horizon) := hEnd.symm ▸ hFinal
  refine ⟨trace,flat,hStart.trans hInit,hDone,?_,fun r => ⟨hReply r,(hCommands r).2⟩,?_⟩
  · intro r
    rw [← hReply r]
    exact (hCommands r).1
  · exact R.literalForestRecordFold records _ (fun j n ψ => (hRecords j n).2 ψ)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralReportBranch


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram TriorthogonalCCZ

private theorem cvqcPrivate2_ofFn_precompose_finCongr {a b : ℕ} (h : a = b) {α : Type*} (f : Fin a → α) :
    List.ofFn (f ∘ (finCongr h).symm) = List.ofFn f := by
  subst b
  rfl

/-- Read a checked strict branch at the original protocol's CCZ
clock. The terminal callback receives that branch's actual final state
and its exact physical projector output. -/
theorem originalCCZLiteralReport_branch {v depth : ℕ}
    {V beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {offset bank retained seed : Str → Str} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFit : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    (R : NativeCCZRun v depth (Pprep lam C).n) (hHorizon : R.horizon = protocolCCZDistillationRounds lam C) :
    let x := commonInput lam C
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let count := protocolCCZDistillationRounds lam C
    let e := finCongr hHorizon
    let read (tr : Transcript) := R.stateAt split tracks past.length (V.msgBound x) tr
    (∀ q, past <+: q → prior.output (prior.view x tape q) = (read q).map (fun _ => []) ∧
      ∀ h : q.length-past.length < R.horizon,
        V.next (V.view x tape q) = ((read q).map (R.command split tracks (q.length-past.length) gates reports h)).getD []) →
    ∀ (raw : Fin R.horizon → Qubits reports) (trace : ℕ → NativeCCZKeyState v)
      (record : Fin R.horizon → SharedEvalRecord ambient gates reports) (ψ : QState ambient) (weight : ℝ),
    let result := (List.ofFn record).foldl sharedEvalCoreStep ψ
    let words (q : Transcript) := ∀ j : Fin count,
      (q[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw (e.symm j)))
    trace 0 = NativeCCZKeyState.initial ambient R.nodes →
    (∀ j : Fin R.horizon, R.advance split tracks j.val (List.ofFn (raw j)) (trace j.val) = some (trace (j.val+1))) →
    (∀ j : Fin R.horizon, (record j).reply = raw j ∧ R.command split tracks j.val gates reports j.isLt (trace j.val) =
      evalProgram ambient gates reports (record j).circuit (record j).dataFits) →
    (∀ q, past <+: q → q.length = past.length+count →
      prior.output (prior.view x tape q) = some [] → read q = some (trace R.horizon) →
      OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape q result ∧ bornWeight result = weight) →
    let row (j : Fin count) := record (e.symm j)
    (∀ j, (row j).reply = raw (e.symm j)) ∧
    (∀ q, past <+: q → q.length = past.length+count → words q →
      (∀ j : Fin count, (V.next (V.view x tape (q.take (past.length+j.val)))).take (V.msgBound x) =
        evalProgram ambient gates reports (row j).circuit (row j).dataFits) ∧
      OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape q
        ((List.ofFn row).foldl sharedEvalCoreStep ψ)) ∧ bornWeight ((List.ofFn row).foldl sharedEvalCoreStep ψ) = weight := by
  intro x ambient gates reports count e read hController raw trace record ψ weight result words
    hInit hAdvance hCommands hTarget row
  have hFold : (List.ofFn row).foldl sharedEvalCoreStep ψ = result :=
    congrArg (fun rows => rows.foldl sharedEvalCoreStep ψ) (cvqcPrivate2_ofFn_precompose_finCongr hHorizon record)
  have hAt (q : Transcript) (hq : past <+: q) (hLength : q.length = past.length+count) (hWords : words q) :
      prior.output (prior.view x tape q) = some [] ∧ read q = some (trace R.horizon) ∧
      ∀ j : Fin R.horizon, (record j).reply = raw j ∧
        (V.next (V.view x tape (q.take (past.length+j.val)))).take (V.msgBound x) =
          evalProgram ambient gates reports (record j).circuit (record j).dataFits := by
    have hWords' (j : Fin R.horizon) : (q[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw j)) := by
      have h := hWords (e j)
      change (q[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw (e.symm (e j)))) at h
      simpa only [Equiv.symm_apply_apply] using h
    exact protocolOriginalCCZController_literalReports split tracks hFit lam C tape past q R hq
      (hLength.trans (congrArg (past.length+·) hHorizon.symm)) hController raw trace record hInit hWords' hAdvance hCommands
  refine ⟨fun j => (hCommands (e.symm j)).1,?_,?_⟩
  · intro q hPrefix hLength hWords
    have h := hAt q hPrefix hLength hWords
    refine ⟨fun j => (h.2.2 (e.symm j)).2,?_⟩
    rw [hFold]
    exact (hTarget q hPrefix hLength h.1 h.2.1).1
  · let suffix : Transcript := List.ofFn (fun j : Fin count => ([],List.ofFn (raw (e.symm j))))
    let q := past++suffix
    have hPrefix : past <+: q := ⟨suffix,rfl⟩
    have hLength : q.length = past.length+count := by simp only [q,suffix,List.length_append,List.length_ofFn]
    have hWords : words q := by
      intro j
      change ((past++suffix)[past.length+j.val]?).map Prod.snd = _
      rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
      simp only [suffix,List.getElem?_ofFn,dif_pos j.isLt,Option.map_some]
    have h := hAt q hPrefix hLength hWords
    exact (congrArg bornWeight hFold).trans (hTarget q hPrefix hLength h.1 h.2.1).2

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZStrictWordFromRaw


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

/-- Replay a strict raw forest on the original accepted chart. The local models
certify the same projected records as the chronological verifier trace. -/
theorem originalCCZStrictWord_fromRaw {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hGates : 195*(3*7^v) ≤ gates) (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (raw : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) :
    let roots := Fin (cczRootJobIndices R.jobs).length
    let chart := R.originalCCZReplayBlock B hJobs
    let aux (j : roots) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := (chart j).originalPacketPad (.inr (n,a)) B.keyDigits
    let order (j : roots) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :=
      R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before n) i g) false
    let leaf (j : roots) (l : Fin (14^depth)) (r : Fin 3) := (chart j).originalPacketPad (.inl (l,r)) B.keyDigits
    let render := R.literalRenderForestReports (originalNodeReportEmbedding hUse hSyndrome hBell) raw
    R.OriginalForestReportsStrict split tracks aux order leaf raw →
    ∃ (member : roots → CCZPublicMembers depth)
      (model : ∀ (j : roots) (n : CCZTreeNode depth), HonestPlacedNodeReplay (v := v) n (member j) split tracks R.π)
      (trace : ℕ → NativeCCZKeyState v) (record : Fin R.horizon → SharedEvalRecord ambient gates reports),
    let keys j := treeSourceKeys (member j) split tracks R.π (model j) (leaf j)
    (∀ j n, (model j n).useRaw = (raw j n).1 ∧ (model j n).syndromeRaw = (raw j n).2.1 ∧
      (model j n).decoderRaw = (raw j n).2.2) ∧
    (∀ j n i, childInitialKeys n (member j) split tracks R.π (model j n) i = keys j (n.childSource i)) ∧
    (∀ j n, OriginalNodeReplayMatches split tracks R.π n (member j) (aux j n)
      (originalTreeChildKeys split tracks R.π (aux j) (order j) (leaf j) (raw j) n) (order j n) (raw j n) (model j n)) ∧
    trace 0 = NativeCCZKeyState.initial ambient R.nodes ∧
    R.OriginalCCZForestFrontier B hJobs member keys R.nodes (trace R.horizon) ∧
    (∀ r : Fin R.horizon, R.advance split tracks r.val (List.ofFn (render r)) (trace r.val) = some (trace (r.val+1))) ∧
    (∀ r : Fin R.horizon, (record r).reply = render r ∧
      R.command split tracks r.val gates reports r.isLt (trace r.val) = evalProgram ambient gates reports (record r).circuit (record r).dataFits) ∧
    ∀ ψ, (List.ofFn record).foldl sharedEvalCoreStep ψ =
      (List.finRange (cczRootJobIndices R.jobs).length).foldl (fun φ j =>
        (cczTreeNodeOrder depth).foldl (fun q n =>
          (chart j).projectPlacedNode n (member j) split tracks (raw j n).1 (raw j n).2.1 (raw j n).2.2 q) φ) ψ := by
  intro roots chart aux order leaf render hValid
  obtain ⟨member,model,hLocal,hRaw,hChildren,hMatch⟩ := R.originalCCZStrictForestModels B hJobs split tracks raw hValid
  let keys (j : roots) := treeSourceKeys (member j) split tracks R.π (model j) (leaf j)
  have hLiteralInputs (j : roots) (n : CCZTreeNode depth) :
      Nonempty (OriginalNodeLiteralInputs n (member j) split tracks R.π (order j n) (aux j n)
        (fun i => keys j (n.childSource i)) (raw j n) (model j n).final (model j n).decoderScalar
        (originalNodeDecodedCandidates split tracks R.π (order j n) (aux j n) (fun i => keys j (n.childSource i)) (raw j n).1)) := by
    let inputs (i : Fin 14) := keys j (n.childSource i)
    have hCert : OriginalNodeReplayMatches split tracks R.π n (member j) (aux j n) inputs (order j n) (raw j n) (model j n) :=
      (hMatch j n).transport_child inputs (hChildren j n)
    have hStrict : OriginalNodeStrictReplayAt split tracks R.π (order j n) (aux j n) inputs n (raw j n) :=
      (originalNodeStrictResult_isSome split tracks R.π (order j n) (aux j n) inputs n (raw j n)).mp
        (congrArg Option.isSome (hLocal j n))
    exact originalNodeLiteralInputs_of_decoder n (member j) split tracks R.π (order j n) (aux j n) inputs
      (raw j n) (model j n).final (model j n).decoderScalar hStrict hCert.members hCert.decode_eq
  obtain ⟨trace,record,hInitial,hFinal,hAdvance,hCommands,hFold⟩ := R.originalCCZStrictForestWord B hJobs hRoster split tracks
    hGates hUse hSyndrome hBell raw member keys (fun j n => (model j n).final) (fun j n => (model j n).decoderScalar)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hLiteralInputs
  exact ⟨member,model,trace,record,fun j n => ⟨(hRaw j n).1,(hRaw j n).2.1,(hRaw j n).2.2.1⟩,
    hChildren,hMatch,hInitial,hFinal,hAdvance,hCommands,hFold⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


