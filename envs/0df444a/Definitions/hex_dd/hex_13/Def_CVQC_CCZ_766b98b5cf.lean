-- Prove2me | Definitions.hex_dd.hex_13.Def_CVQC_CCZ_766b98b5cf
-- name    : CVQC_CCZ_766b98b5cf
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:27:08.545001+00:00
-- url     : https://prove2.me/theorems/dd13c8c9-3871-501d-affc-b4c85a045eac
-- title:
--   CCZ Forest Native Guards
-- statement:
--   - **CCZ Forest Native Guards.** A nonempty accepted forest supplies an actual prover step for every scheduled original cut. The last original Bell guard forces the last scheduled reply to be present in the arbitrary prover's tape.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZForestNativeGuards](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZForestNativeGuards.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZForestNativeGuards.lean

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

import Definitions.hex_fc.hex_ec.Def_CVQC_CCZ_ce819a4c4d
import Definitions.hex_56.hex_f2.Def_CVQC_CCZ_1ed130f835
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba



set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation NativeFixedTranscript
open CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Cuts := 14*10

private theorem forestLocalRound {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (j : Fin R.nodes) (k : Fin Rounds) (h : j.val*Rounds+k.val < R.horizon) :
    R.localRound (j.val*Rounds+k.val) h = k := by
  apply Fin.ext
  change (j.val*Rounds+k.val)%Rounds = k.val
  rw [Nat.mul_comm j.val Rounds,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]

/-- A nonempty accepted forest supplies an actual prover step for every
scheduled original cut. The last original Bell guard forces the last
scheduled reply to be present in the arbitrary prover's tape. -/
theorem acceptedForest_schedule_complete {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ)
    (a : Path P start R.horizon) (initial : Transcript) (hInit : initial.length = start)
    (last : NativeCCZKeyState v) :
    let tr := initial ++ (adaptiveRecords P next start R.horizon a initial).map Prod.snd
    R.stateAt split tracks start cap tr = some last →
      R.horizon = 0 ∨ start+R.horizon ≤ P.steps.length := by
  intro tr hAccept
  by_cases hZero : R.horizon = 0
  · exact Or.inl hZero
  right
  have hLength : tr.length = start+R.horizon := by
    simp only [tr,List.length_append,List.length_map,adaptiveRecords_length,hInit]
  have hAccept' : R.stateAt split tracks start cap (tr.take (start+R.horizon)) = some last := by
    rwa [← hLength,List.take_length]
  obtain ⟨_,_,_,_,hStep⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap R.horizon tr
    hLength.ge le_rfl last hAccept'
  have hNodes : 0 < R.nodes := by
    by_contra hn
    have hz : R.nodes = 0 := Nat.eq_zero_of_not_pos hn
    exact hZero (show R.nodes*Rounds = 0 by rw [hz,Nat.zero_mul])
  let rank : Fin R.nodes := ⟨R.nodes-1,by omega⟩
  let g : Fin 11 := 10
  let k := originalNodeDecoderRound g
  let i := rank.val*Rounds+k.val
  have hi : i+1 = R.horizon := by
    change (R.nodes-1)*154+153+1 = R.nodes*154
    omega
  have hFit : i < R.horizon := by omega
  have hWidth := (hStep i hFit).2
  have hLocal : R.localRound i hFit = k := forestLocalRound R rank k hFit
  rw [hLocal] at hWidth
  have hk : cczDistillationRoundAt k = .decoderH g := cczDistillationRoundAt_hadamard g
  unfold cczDistillationVerifiedWidth at hWidth
  rw [hk] at hWidth
  by_contra hLen
  have hMissing : P.steps[start+i]? = none := List.getElem?_eq_none (by omega)
  let F := NativePacketPathFields.adaptive P next start R.horizon a initial
  have hActor : F.step i = ⟨[],[],[]⟩ := by
    have ht := NativePacketPathFields.adaptive_step P next start R.horizon a initial i hFit
    rw [hMissing] at ht
    exact ht
  have hNoReply : List.ofFn (F.raw i) = [] := List.length_eq_zero_iff.mp (by rw [List.length_ofFn,hActor]; rfl)
  have hRaw := NativePacketPathFields.adaptive_raw_at P next start R.horizon a initial i hFit
  dsimp only at hRaw
  rw [hInit,List.getD_eq_getElem?_getD] at hRaw
  change List.ofFn (F.raw i) = (tr[start+i]?.getD ([],[])).2 at hRaw
  have hEmpty : ((tr[start+i]?).map Prod.snd).getD [] = [] := by
    have he : (tr[start+i]?.getD ([],[])).2 = ((tr[start+i]?).map Prod.snd).getD [] := by
      cases tr[start+i]? <;> rfl
    exact he.symm.trans (hRaw.symm.trans hNoReply)
  change 2*(3*7^v) ≤ ((((tr[start+i]?).map Prod.snd).getD []).take cap).length at hWidth
  rw [hEmpty,List.take_nil,List.length_nil] at hWidth
  exact (not_le_of_gt (by positivity : 0 < 2*(3*7^v))) hWidth

/-- An accepted original node boundary supplies all 154 actual prover
steps and every verified width of that node. This applies to a passing
prefix without requiring a successful later CCZ or target reply. -/
theorem acceptedNodePrefix_schedule_complete {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (j : Fin R.nodes)
    (a : Path P (start+j.val*Rounds) Rounds) (history : Transcript)
    (hHistory : history.length = start+j.val*Rounds) (last : NativeCCZKeyState v) :
    let begin := start+j.val*Rounds
    let tr := adaptiveResourceHistory P next begin Rounds a history
    let F := NativePacketPathFields.adaptive P next begin Rounds a history
    R.stateAt split tracks start cap tr = some last →
      begin+Rounds ≤ P.steps.length ∧
      ∀ k : Fin Rounds, cczDistillationVerifiedWidth v k ≤ ((List.ofFn (F.raw k.val)).take cap).length := by
  intro begin tr F hAccept
  let count := (j.val+1)*Rounds
  have hCount : j.val*Rounds+Rounds = count := (Nat.succ_mul j.val Rounds).symm
  have hCountLe : count ≤ R.horizon := Nat.mul_le_mul_right Rounds (Nat.succ_le_of_lt j.isLt)
  have hLen : tr.length = start+count := by
    calc
      tr.length = (start+j.val*Rounds)+Rounds :=
        (adaptiveResourceHistory_length P next begin Rounds a history).trans (congrArg (·+Rounds) hHistory)
      _ = _ := (Nat.add_assoc _ _ _).trans (congrArg (start+·) hCount)
  have hAccepted : R.stateAt split tracks start cap (tr.take (start+count)) = some last := by
    rw [← hLen,List.take_length]
    exact hAccept
  obtain ⟨_,_,_,_,hStep⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap count tr
    hLen.ge hCountLe last hAccepted
  have hWidth (k : Fin Rounds) : cczDistillationVerifiedWidth v k ≤ ((List.ofFn (F.raw k.val)).take cap).length := by
    have hk : j.val*Rounds+k.val < count := by rw [← hCount]; exact Nat.add_lt_add_left k.isLt _
    have h := (hStep (j.val*Rounds+k.val) hk).2
    rw [forestLocalRound R j k (hk.trans_le hCountLe)] at h
    have hRaw := NativePacketPathFields.adaptive_raw_at P next begin Rounds a history k.val k.isLt
    dsimp only at hRaw
    rw [hHistory,List.getD_eq_getElem?_getD] at hRaw
    change List.ofFn (F.raw k.val) = (tr[begin+k.val]?.getD ([],[])).2 at hRaw
    have hWord : ((tr[start+(j.val*Rounds+k.val)]?).map Prod.snd).getD [] =
        List.ofFn (F.raw k.val) := by
      rw [← Nat.add_assoc]
      change ((tr[begin+k.val]?).map Prod.snd).getD [] = _
      rw [hRaw]
      cases tr[begin+k.val]? <;> rfl
    change cczDistillationVerifiedWidth v k ≤
      ((((tr[start+(j.val*Rounds+k.val)]?).map Prod.snd).getD []).take cap).length at h
    rw [hWord] at h
    exact h
  refine ⟨?_,hWidth⟩
  let g : Fin 11 := 10
  let lastRound := originalNodeDecoderRound g
  have hTerminal : lastRound.val+1 = Rounds := rfl
  have hLast := hWidth lastRound
  have hBell : cczDistillationRoundAt lastRound = .decoderH g := cczDistillationRoundAt_hadamard g
  unfold cczDistillationVerifiedWidth at hLast
  rw [hBell] at hLast
  by_contra hShort
  have hMissing : P.steps[begin+lastRound.val]? = none := List.getElem?_eq_none (by omega)
  have hActor : F.step lastRound.val = ⟨[],[],[]⟩ := by
    have h := NativePacketPathFields.adaptive_step P next begin Rounds a history lastRound.val lastRound.isLt
    rw [hMissing] at h
    exact h
  have hEmpty : List.ofFn (F.raw lastRound.val) = [] :=
    List.length_eq_zero_iff.mp (by rw [List.length_ofFn,hActor]; rfl)
  rw [hEmpty,List.take_nil,List.length_nil] at hLast
  exact (not_le_of_gt (by positivity : 0 < 2*(3*7^v))) hLast

/-- Every original accepted physical forest path gives the chronological
use, syndrome and Bell guards on the exact native records of each node,
with the actual output keys shared between parents and children. -/
theorem acceptedForest_nativeGuards {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ)
    (a : Path P start R.horizon) (initial : Transcript) (hInit : initial.length = start)
    (last : NativeCCZKeyState v) :
    let tr := initial ++ (adaptiveRecords P next start R.horizon a initial).map Prod.snd
    let F := NativePacketPathFields.adaptive P next start R.horizon a initial
    let member (j : Fin (cczRootJobIndices R.jobs).length) := cczStateMembers (j.val*cczDistillationNodes depth) last.verifierState
    R.stateAt split tracks start cap tr = some last →
    ∃ keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3,
      (∀ j l r, keys j (.inl l) r = (R.originalCCZReplayBlock B hJobs j).originalPacketPad (.inl (l,r)) B.keyDigits) ∧
      (∀ (positive : 0 < depth) j,
        let L := R.originalCCZReplayBlock B hJobs j
        let first := j.val*cczDistillationNodes depth
        last.live (targetCCZRootPlacement L positive first last)
          (targetCCZRootOrigin L positive first last B.keyDigits) = keys j (.inr (cczTreeRoot positive))) ∧
      ∀ j node,
        let L := R.originalCCZReplayBlock B hJobs j
        let K (p : CCZNodeAuxPacket) := L.originalPacketPad (.inr (node,p)) B.keyDigits
        let child i := keys j (node.childSource i)
        let A := originalNodeFieldSuffix F ((R.literalForestNodeEquiv (j,node)).val*Rounds)
        ∃ (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel),
          let E := originalNodeRetainedTapeEquiv R.π split tracks b bell
          let t := E (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
          (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix A 1) R.π split tracks b).passes 0 Cuts t.1 ∧
          originalNodeSyndromePasses R.π cap A (originalNodeSyndromeKeys node (member j) split tracks R.π K child b) ∧
          (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix A 143) R.π bell).passes 0 11 t.2.2.1 ∧
          t.2.2.2.2.2 = keys j (.inr node) := by
  intro tr F member hAccept
  have hLength : tr.length = start+R.horizon := by
    simp only [tr,List.length_append,List.length_map,adaptiveRecords_length,hInit]
  have hAccept' : R.stateAt split tracks start cap (tr.take (start+R.horizon)) = some last := by
    rwa [← hLength,List.take_length]
  obtain ⟨trace,_,_,_,hStep⟩ := R.stateAt_literal_acceptedTrajectory split tracks start cap R.horizon tr
    hLength.ge le_rfl last hAccept'
  obtain ⟨s,keys,hLast,_,hFrontier,hLeaf,hNode⟩ := R.acceptedForest_recoverOriginal B hJobs hRoster split tracks start cap tr
    hLength.ge last hAccept'
  have hFinal : R.OriginalCCZForestFrontier B hJobs member keys R.nodes last := by
    have hz := hFrontier R.nodes le_rfl
    change R.OriginalCCZForestFrontier B hJobs member keys R.nodes (s R.horizon) at hz
    rwa [hLast] at hz
  refine ⟨keys,hLeaf,?_,?_⟩
  · intro positive j L first
    funext r
    rw [L.targetCCZRootPad_eq_liveTreePad]
    exact (R.originalCCZForestFrontier_root B hJobs member keys positive last hFinal j).2 r
  intro j node L K child A
  let rank := R.literalForestNodeEquiv (j,node)
  have hRank (k : Fin Rounds) : rank.val*Rounds+k.val < R.horizon := by
    have h := ((finProdFinEquiv : Fin R.nodes × Fin Rounds ≃ Fin (R.nodes*Rounds)) (rank,k)).isLt
    change k.val+Rounds*rank.val < R.nodes*Rounds at h
    rwa [Nat.mul_comm Rounds rank.val,Nat.add_comm] at h
  have hRaw (k : Fin Rounds) : (List.ofFn (A.raw k.val)).take cap = R.acceptedNodeClippedReplies start cap tr j node k := by
    have h := NativePacketPathFields.adaptive_raw_at P next start R.horizon a initial (rank.val*Rounds+k.val) (hRank k)
    dsimp only at h
    rw [hInit,List.getD_eq_getElem?_getD] at h
    change List.ofFn (A.raw k.val) = (tr[start+(rank.val*Rounds+k.val)]?.getD ([],[])).2 at h
    rw [h]
    unfold acceptedNodeClippedReplies
    cases tr[start+(rank.val*Rounds+k.val)]? <;> rfl
  have hWidth (k : Fin Rounds) : cczDistillationVerifiedWidth v k ≤ ((List.ofFn (A.raw k.val)).take cap).length := by
    have h := (hStep (rank.val*Rounds+k.val) (hRank k)).2
    rw [forestLocalRound R rank k (hRank k)] at h
    rw [hRaw k]
    exact h
  have hU (k : Fin Cuts) : nativeUseLayerGroupWidth v k ≤ ((List.ofFn (A.raw (1+k.val))).take cap).length := by
    let i : Fin Rounds := ⟨1+k.val,by have hk : k.val < 140 := k.isLt; change 1+k.val < 154; omega⟩
    rw [← cczDistillationVerifiedWidth_useLayer v k]
    exact hWidth i
  have hS : 36*(3*7^v) ≤ ((List.ofFn (A.raw 141)).take cap).length := hWidth ⟨141,by decide⟩
  have hB (g : Fin 11) : 2*(3*7^v) ≤ ((List.ofFn (A.raw (143+g.val))).take cap).length := by
    have h := hWidth (originalNodeDecoderRound g)
    unfold cczDistillationVerifiedWidth at h
    have hg : cczDistillationRoundAt (originalNodeDecoderRound g) = .decoderH g := cczDistillationRoundAt_hadamard g
    rw [hg] at h
    exact h
  obtain ⟨b,z,⟨hCert⟩,hRetained⟩ := hNode j node
  have hClipped : (fun k : Fin Rounds => (List.ofFn (A.raw k.val)).take cap) =
      R.acceptedNodeClippedReplies start cap tr j node := funext hRaw
  rw [← hClipped] at hCert
  obtain ⟨bell,hUse,hSyndrome,hDecoder,hRoot⟩ :=
    originalNodeRetainedTape_passes node (member j) R.π split tracks _ K child cap A b z.1 z.2 hU hS hB hCert
  exact ⟨b,bell,hUse,hSyndrome,hDecoder,hRoot.trans (funext hRetained).symm⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


