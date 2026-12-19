-- Prove2me | Definitions.hex_cb.hex_ef.Def_CVQC_CCZ_84128f6f88
-- name    : CVQC_CCZ_84128f6f88
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:30:06.516326+00:00
-- url     : https://prove2.me/theorems/cbefcc9f-37f6-568c-8bcb-c9f2323a93c6
-- title:
--   CCZ Original Local Guards
-- statement:
--   - **CCZ Original Local Guards.** A passing original node refinement installs its checked member and retained pad at the next actual controller boundary, starting from an admitted live frontier.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalLocalGuards](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalLocalGuards.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalLocalGuards.lean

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

import Definitions.hex_7b.hex_0a.Def_CVQC_CCZ_26ea40666c
import Definitions.hex_0b.hex_65.Def_CVQC_CCZ_aa74dbe3bb



set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10400
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeUsePads originalNodeSyndromeKeys

private abbrev Rounds := cczDistillationNodeRounds

/-- A passing original node refinement installs its checked member and retained pad
at the next actual controller boundary, starting from an admitted live frontier. -/
theorem stateAt_literalPreparedNode_of_guards {v depth ambient lam reports n : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start cap : ℕ)
    (tr : Transcript) (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (F : NativePacketPathFields n) (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    let raw := R.acceptedNodeClippedReplies start cap tr j node
    let input := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let E := originalNodeRetainedTapeEquiv R.π split tracks b bell
    start+(rank+1)*Rounds ≤ tr.length →
    R.stateAt split tracks start cap (tr.take (start+rank*Rounds)) = some seed →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    (∀ k : Fin Rounds, raw k = (List.ofFn (F.raw k.val)).take cap) →
    (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (ord i)) →
    originalNodeTapeGuards R.π split tracks cap F input.1 input.2.1 input.2.2 (b,bell) →
    ∃ last, R.stateAt split tracks start cap (tr.take (start+(rank+1)*Rounds)) = some last ∧
      cczStateMembers first last.verifierState node = member j node ∧
      P.liveTreePad B.keyDigits last ∘ node.retainedPacket (member j) = (E input).2.2.2.2.2 := by
  intro rank first P K child ord raw input E hLength hAt hFrontier hRaw hMember hGuards
  have hWidth (k : Fin Rounds) : cczDistillationVerifiedWidth v k ≤ (raw k).length := by
    rw [hRaw k]
    exact originalNodeTapeGuards_verifiedWidth R.π split tracks cap F input.1 input.2.1 input.2.2 (b,bell) hGuards k
  obtain ⟨hNode,hChild,hFresh,hCells,hEarlier⟩ := R.originalCCZForestFrontier_nodeInputs B hJobs member keys j node seed hFrontier
  obtain ⟨final,scalar,hLiteral,hKey⟩ := originalNodeTapeGuards_literalInputs node (member j) R.π split tracks ord K child cap F b bell
    hMember hGuards
  have hRecord : originalNodeClippedRecord v raw = originalNodeClippedRecord v (fun k => (List.ofFn (F.raw k.val)).take cap) :=
    congrArg (originalNodeClippedRecord v) (funext hRaw)
  obtain ⟨path⟩ := P.originalStrictNode_keyPath_onClipped node (member j) first hNode B.keyDigits split tracks R.π R.orders
    hUse hSyn hBell child seed hFrontier.valid hChild hFresh hCells hEarlier raw hWidth final scalar (hRecord.symm ▸ hLiteral)
  let last := path.state 154
  have hState := R.stateAt_literalPreparedNodePath B hJobs hRoster split tracks start cap tr j node (member j) seed final
    hLength hAt path (154 : Fin (Rounds+1))
  have hEnd : start+rank*Rounds+(154 : Fin (Rounds+1)).val = start+(rank+1)*Rounds := by
    change start+rank*Rounds+Rounds = start+(rank+1)*Rounds
    rw [Nat.succ_mul,Nat.add_assoc]
  rw [hEnd] at hState
  refine ⟨last,hState,path.finishMember,?_⟩
  have hPhysical (r : Fin 3) : P.liveTreePad B.keyDigits last (node.retainedPacket (member j) r) =
      final (firstCandidateAddress r) := path.retained r
  have hFun : P.liveTreePad B.keyDigits last ∘ node.retainedPacket (member j) = final ∘ firstCandidateAddress :=
    funext hPhysical
  have hKey' : (E input).2.2.2.2.2 = final ∘ firstCandidateAddress := hKey
  exact hFun.trans hKey'.symm

/-- An admitted original boundary gives the corresponding strict guards and
exact retained output key on the same completed node replies. -/
theorem stateAt_literalPreparedNode_guards {v depth ambient lam n : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start cap : ℕ)
    (tr : Transcript) (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (seed last : NativeCCZKeyState v) (F : NativePacketPathFields n) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    let raw := R.acceptedNodeClippedReplies start cap tr j node
    let input := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    start+(rank+1)*Rounds ≤ tr.length →
    R.stateAt split tracks start cap (tr.take (start+rank*Rounds)) = some seed →
    R.stateAt split tracks start cap (tr.take (start+(rank+1)*Rounds)) = some last →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    (∀ k : Fin Rounds, raw k = (List.ofFn (F.raw k.val)).take cap) →
    cczStateMembers first last.verifierState node = member j node →
    ∃ (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel),
      (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (ord i)) ∧
      originalNodeTapeGuards R.π split tracks cap F input.1 input.2.1 input.2.2 (b,bell) ∧
      (originalNodeRetainedTapeEquiv R.π split tracks b bell input).2.2.2.2.2 =
        P.liveTreePad B.keyDigits last ∘ node.retainedPacket (member j) := by
  intro rank first P K child ord raw input hLength hAt hFinal hFrontier hRaw hMember
  let count := (rank+1)*Rounds
  have hCount : count ≤ R.horizon := Nat.mul_le_mul_right _ (R.literalForestNodeEquiv (j,node)).isLt
  obtain ⟨trace,_,hLast,hTrace,hStep⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap count tr
    hLength hCount last hFinal
  let st (k : Fin (Rounds+1)) := trace (rank*Rounds+k.val)
  have hPrev : st 0 = seed := by
    have ht := hTrace (rank*Rounds) (by unfold count; rw [Nat.succ_mul]; omega)
    exact Option.some.inj (ht.symm.trans hAt)
  have hEnd : st 154 = last := by
    change trace (rank*Rounds+Rounds) = last
    rw [← Nat.succ_mul]
    exact hLast
  have hLocal (k : Fin Rounds) : P.roundAdvance split tracks node first R.π R.orders B.keyDigits k
      (raw k) (st k.castSucc) = some (st k.succ) := by
    let clock := rank*Rounds+k.val
    let r : Fin R.horizon := finProdFinEquiv (R.literalForestNodeEquiv (j,node),k)
    have hr : r.val = clock := by
      change k.val+Rounds*rank = _
      unfold clock
      ac_rfl
    have hInner : clock < count := by unfold clock count; rw [Nat.succ_mul]; exact Nat.add_lt_add_left k.isLt _
    have hNative := (R.literalPreparedNodeRound B hJobs hRoster split tracks j node k (raw k) (st k.castSucc) B.keyDigits).1
    change R.advance split tracks r.val (raw k) (st k.castSucc) = _ at hNative
    rw [hr] at hNative
    exact hNative.symm.trans (hStep clock hInner).1
  obtain ⟨hNode,hChild,hFresh,hCells,hEarlier⟩ := R.originalCCZForestFrontier_nodeInputs B hJobs member keys j node seed hFrontier
  obtain ⟨hUse,hSyn,hBell,_,_,_,_,b,z,hData,hKeep⟩ := P.literalNode_recoverOriginal split tracks node (member j) first hNode
    R.π R.orders B.keyDigits raw st child (hPrev.symm ▸ hFrontier.valid) (hPrev.symm ▸ hChild) (hPrev.symm ▸ hFresh)
    (hPrev.symm ▸ hCells) (hPrev.symm ▸ hEarlier) (hEnd.symm ▸ hMember) hLocal
  let r := originalNodeClippedRecord v (fun k => (List.ofFn (F.raw k.val)).take cap)
  have hRecord : originalNodeClippedRecord v raw = r := congrArg (originalNodeClippedRecord v) (funext hRaw)
  let literal := Classical.choice hData
  have hLiteral : OriginalNodeLiteralInputs node (member j) split tracks R.π ord K child r z.1 z.2 b :=
    Eq.mp (congrArg (fun raw => OriginalNodeLiteralInputs node (member j) split tracks R.π ord K child raw z.1 z.2 b) hRecord) literal
  have hWidth (k : Fin (14*10)) : nativeUseLayerGroupWidth v k ≤ ((List.ofFn (F.raw (1+k.val))).take cap).length := by
    let a := nativeUseLayerAddress k
    have hAddress : (finProdFinEquiv a).val = k.val := congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)
    have hOrdinal : (useNodeRound a.1 a.2).val = 1+k.val := by
      change 1+(finProdFinEquiv (a.1,a.2)).val = _
      rw [show (a.1,a.2) = a from Prod.eta a,hAddress]
    have hWidth : nativeUseLayerGroupWidth v k = (cczUseReadWord a.2).length*(3*7^v) :=
      (congrArg (NativeUseGroup.width v) (nativeUseLayerGroup_eq_local k)).trans (cczUseReadWord_width v a.2).symm
    have hLen := hUse a.1 a.2
    rw [hRaw _,hOrdinal] at hLen
    rw [hWidth]
    exact hLen
  have hSyn' : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length := by
    rwa [hRaw ⟨141,by decide⟩] at hSyn
  have hBell' (g : Fin 11) : 2*(3*7^v) ≤ ((List.ofFn (F.raw (143+g.val))).take cap).length := by
    have hh := hBell g
    rwa [hRaw (originalNodeDecoderRound g)] at hh
  obtain ⟨bell,hUsePass,hSynPass,hBellPass,hKey⟩ := originalNodeRetainedTape_passes node (member j) R.π split tracks ord K child
    cap F b z.1 z.2 hWidth hSyn' hBell' hLiteral
  let u := nativeCCZOriginalLayerTapeEquiv R.π split tracks b input.1
  have hS : nodeSyndromeInputKeyEquiv v (u.2.1,input.2.1) = originalNodeSyndromeKeys node (member j) split tracks R.π K child b :=
    (nodeSyndromeInputKeyEquiv_apply u.2.1 input.2.1).trans
      (originalNodePauliTape_syndromeKeys node (member j) R.π split tracks b K child)
  have hKeep' : P.liveTreePad B.keyDigits last ∘ node.retainedPacket (member j) = z.1 ∘ firstCandidateAddress := by
    rw [← hEnd]
    exact funext hKeep
  have hSynPass' : originalNodeSyndromePasses R.π cap F (nodeSyndromeInputKeyEquiv v (u.2.1,input.2.1)) :=
    hS.symm ▸ hSynPass
  let t := originalNodeRetainedTapeEquiv R.π split tracks b bell input
  have hUsePass' : (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) R.π split tracks b).passes 0 (14*10) t.1 :=
    hUsePass
  have hBellPass' : (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) R.π bell).passes 0 11 t.2.2.1 :=
    hBellPass
  have hGuards : originalNodeTapeGuards R.π split tracks cap F input.1 input.2.1 input.2.2 (b,bell) :=
    ⟨hUsePass',hSynPass',hBellPass'⟩
  have hRetained := hKey.trans hKeep'.symm
  exact ⟨b,bell,hLiteral.members,hGuards,hRetained⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


