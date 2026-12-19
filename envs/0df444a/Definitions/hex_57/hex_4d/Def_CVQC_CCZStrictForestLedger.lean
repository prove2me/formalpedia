-- Prove2me | Definitions.hex_57.hex_4d.Def_CVQC_CCZStrictForestLedger
-- name    : CVQC_CCZStrictForestLedger
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T03:45:09.477039+00:00
-- url     : https://prove2.me/theorems/574d770d-e27f-51ab-950f-218b9e36e12c
-- title:
--   CCZ Strict Forest Ledger and Literal Inputs
-- statement:
--   A strict original CCZ forest induces a ledger indexed by the native node paths. The literal node inputs are determined by the certified decoder report.
--
--   Lean formal source: [Lem_QSampVerif_ProtocolCCZStrictForestLedger](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZStrictForestLedger.lean), [Lem_QSampVerif_CCZNativeOriginalLiteralInputs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLiteralInputs.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZStrictForestLedger.lean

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

import Definitions.hex_bd.hex_27.Def_CVQC_CCZ_325adc7b0a
import Definitions.hex_fc.hex_f2.Def_CVQC_CCZ_ec10e3a629
import Definitions.hex_39.hex_d4.Def_CVQC_CCZ_cffb156991


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZStrictForestLedger


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9800

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram
open TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

private theorem cvqcPrivate3_chooseOnLedger {α β σ γ : Type*} (e : α ≃ β) (state : β → σ)
    (good : α → σ → γ → Prop) (h : ∀ i, ∃ record, good (e.symm i) (state i) record) :
    ∃ record : β → γ, ∀ a, good a (state (e a)) (record (e a)) := by
  choose record hRecord using h
  refine ⟨record,fun a => ?_⟩
  exact Eq.mp (congrArg (fun j => good j (state (e a)) (record (e a))) (e.symm_apply_apply a)) (hRecord (e a))

/-- Exact physical records and the carried pad store for the strict
node reports at all original root and node indices. -/
theorem originalCCZStrictForestLedger {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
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
    let children (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth) (i : Fin 14) := keys j (n.childSource i)
    (∀ j l r, keys j (.inl l) r = (chart j).originalPacketPad (.inl (l,r)) B.keyDigits) →
    (∀ j n r, keys j (.inr n) r = final j n (firstCandidateAddress r)) →
    (∀ j n, Nonempty (OriginalNodeLiteralInputs n (member j) split tracks R.π (order j n) (aux j n)
      (children j n) (raw j n) (final j n) (scalar j n)
      (originalNodeDecodedCandidates split tracks R.π (order j n) (aux j n) (children j n) (raw j n).1))) →
    ∃ (boundary : Fin (R.nodes+1) → NativeCCZKeyState v)
      (path : Fin R.nodes → Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
      (records : Fin R.nodes → Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports),
      boundary 0 = NativeCCZKeyState.initial ambient R.nodes ∧
      R.OriginalCCZForestFrontier B hJobs member keys R.nodes (boundary (Fin.last R.nodes)) ∧
      (∀ i, path i 0 = boundary i.castSucc ∧ path i 154 = boundary i.succ) ∧
      ∀ j n, let i := R.literalForestNodeEquiv (j,n)
        let P := chart j
        let first := j.val*cczDistillationNodes depth
        let r := raw j n
        (∀ k, (records i k).circuit = P.roundEval split tracks n (cczStateMembers first (path i k.castSucc).verifierState) k ∧
          (records i k).reply = originalNodePaddedReply r.1 r.2.1 r.2.2 hUse hSyndrome hBell k ∧
          P.roundAdvance split tracks n first R.π R.orders B.keyDigits k (List.ofFn (records i k).reply)
            (path i k.castSucc) = some (path i k.succ)) ∧
        ∀ ψ, (List.ofFn (records i)).foldl sharedEvalCoreStep ψ = P.projectPlacedNode n (member j) split tracks r.1 r.2.1 r.2.2 ψ := by
  intro chart aux order children hLeaf hFinal hLiteralInputs
  let ready (i : Fin (R.nodes+1)) := R.OriginalCCZForestFrontier B hJobs member keys i.val
  let LocalGood (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode depth)
      (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
      (rows : Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports) : Prop :=
    let P := chart j
    let first := j.val*cczDistillationNodes depth
    let r := raw j n
    (∀ k, (rows k).circuit = P.roundEval split tracks n (cczStateMembers first (state k.castSucc).verifierState) k ∧
      (rows k).reply = originalNodePaddedReply r.1 r.2.1 r.2.2 hUse hSyndrome hBell k ∧
      P.roundAdvance split tracks n first R.π R.orders B.keyDigits k (List.ofFn (rows k).reply)
        (state k.castSucc) = some (state k.succ)) ∧
    ∀ ψ, (List.ofFn rows).foldl sharedEvalCoreStep ψ = P.projectPlacedNode n (member j) split tracks r.1 r.2.1 r.2.2 ψ
  let good (i : Fin R.nodes) (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v) :=
    let address := R.literalForestNodeEquiv.symm i
    ∃ rows, LocalGood address.1 address.2 state rows
  have hNode (i : Fin R.nodes) (seed : NativeCCZKeyState v) (hReady : ready i.castSucc seed) :
      ∃ path, path 0 = seed ∧ ready i.succ (path 154) ∧ good i path := by
    obtain ⟨⟨j,n⟩,rfl⟩ := R.literalForestNodeEquiv.surjective i
    let P := chart j
    let first := j.val*cczDistillationNodes depth
    let r := raw j n
    change R.OriginalCCZForestFrontier B hJobs member keys (R.literalForestNodeEquiv (j,n)).val seed at hReady
    have hInput := R.originalCCZForestFrontier_nodeInputs B hJobs member keys j n seed hReady
    have hKeyPath := P.originalStrictNode_keyPath n (member j) first hInput.1 B.keyDigits split tracks R.π R.orders
      (order j n) (fun _ _ => rfl) hUse hSyndrome hBell (children j n) seed hReady.valid
      hInput.2.1 hInput.2.2.1 hInput.2.2.2.1 hInput.2.2.2.2 r (final j n) (scalar j n) (hLiteralInputs j n)
    let replay := Classical.choice hKeyPath
    let finish := replay.state 154
    have hOutside := P.originalNodePath_preserves_outside split tracks R.π R.orders n first B.keyDigits
      _ replay.state (replay.start_eq.symm ▸ hReady.valid) replay.step (154 : Fin (cczDistillationNodeRounds+1))
    have hSamePads (a : CCZTreePacket depth) (hAway : a ∉ n.honestNodePackets (member j)) :
        P.liveTreePad B.keyDigits finish a = P.liveTreePad B.keyDigits seed a :=
      P.originalNode_liveTreePad_of_outside n (member j) B.keyDigits seed finish replay.away a hAway
    have hNext := R.originalCCZForestFrontier_step B hJobs member keys hRoster j n seed finish hReady hOutside.1
      replay.finishMember (fun q => (replay.retained q).trans (hFinal j n q).symm) hSamePads
      (fun w hw => (hOutside.2.1 w hw).trans (congrArg (fun st : NativeCCZKeyState v => st.pads[w.val]?) replay.start_eq))
      (fun a hx => replay.control a (fun u g => by rw [← R.literalForestNodeEquiv_val j n]; exact hx u g))
    obtain ⟨rows,hRows,hFold⟩ := P.originalNodeRecords_of_state n (member j) first split tracks replay.state r
      hGates hUse hSyndrome hBell replay.known replay.inputs replay.static
    refine ⟨replay.state,replay.start_eq,hNext,?_⟩
    change ∃ rows, LocalGood (R.literalForestNodeEquiv.symm (R.literalForestNodeEquiv (j,n))).1
      (R.literalForestNodeEquiv.symm (R.literalForestNodeEquiv (j,n))).2 replay.state rows
    rw [Equiv.symm_apply_apply]
    exact ⟨rows,fun k => ⟨(hRows k).1,(hRows k).2,by rw [(hRows k).2]; exact replay.step k⟩,hFold⟩
  obtain ⟨boundary,path,hBegin,hReady,hPath⟩ := R.carryNodePaths ready good
    (NativeCCZKeyState.initial ambient R.nodes) (R.originalCCZForestFrontier_initial B hJobs member keys hLeaf) hNode
  obtain ⟨rows,hRows⟩ := cvqcPrivate3_chooseOnLedger R.literalForestNodeEquiv path (fun a => LocalGood a.1 a.2) (fun i => (hPath i).2.2)
  exact ⟨boundary,path,rows,hBegin,hReady (Fin.last R.nodes),fun i => ⟨(hPath i).1,(hPath i).2.1⟩,fun j n => hRows (j,n)⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalLiteralInputs


set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2100

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation

attribute [local irreducible] originalNodeDecodedCandidates originalUseDecodedCandidate

variable {v depth : ℕ}

private theorem cvqcPrivate4_originalNodeStrict_syndrome (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v)
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (hMember : member node = originalNodeDerivedMembers split tracks π order K child raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys
      (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1 := by
  intro decoded
  have hKeys := originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 member hMember
  rw [show originalNodeSyndromeKeys node member split tracks π K child decoded = _ from hKeys]
  exact hStrict.2.1

private theorem cvqcPrivate4_originalNodeLiteralInputs_make (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ)
    (decoded : Fin 14 → UseDecodedRecord)
    (hUse : ∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i))
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
    (hSyn : zeroSyndromeAccepted v π
      (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1)
    (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π K child decoded)))) 11 = some (final,scalar)) :
    Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child raw final scalar decoded) :=
  ⟨⟨hUse,hMember,hSyn,hDecoder⟩⟩

theorem originalNodeLiteralInputs_of_decoder (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (final : RegisterKeys v 42) (scalar : ℂ)
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (hMember : member node = originalNodeDerivedMembers split tracks π order K child raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
      (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys
        (originalNodeSyndromeKeys node member split tracks π K child decoded)))) 11 = some (final,scalar) →
    Nonempty (OriginalNodeLiteralInputs node member split tracks π order K child raw final scalar decoded) := by
  dsimp only
  intro hDecode
  exact cvqcPrivate4_originalNodeLiteralInputs_make node member split tracks π order K child raw final scalar
    (originalNodeDecodedCandidates split tracks π order K child raw.1)
    (originalNodeStrict_use (split := split) (tracks := tracks) (π := π)
      (aux := K) (keys := child) (secret := order) (raw := raw) (n := node) hStrict)
    (originalNodeStrict_members (split := split) (tracks := tracks) (π := π)
      (node := node) (aux := K) (keys := child) (secret := order) (raw := raw) hMember)
    (cvqcPrivate4_originalNodeStrict_syndrome node member split tracks π order K child raw hStrict hMember) hDecode

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


