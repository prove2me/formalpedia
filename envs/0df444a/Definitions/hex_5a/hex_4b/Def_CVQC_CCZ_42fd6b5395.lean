-- Prove2me | Definitions.hex_5a.hex_4b.Def_CVQC_CCZ_42fd6b5395
-- name    : CVQC_CCZ_42fd6b5395
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:14:58.699687+00:00
-- url     : https://prove2.me/theorems/5a4b2b04-794a-5ad0-a2c5-fbea603269ac
-- title:
--   CCZ Retained Key Replay
-- statement:
--   - **CCZ Retained Key Replay.** The original native feedback has the same strict acceptance and updates when its physical placements and every kept packet pad agree.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZRetainedKeyReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRetainedKeyReplay.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZRetainedKeyReplay.lean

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

import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7
import Definitions.hex_05.hex_d6.Def_CVQC_CCZ_e029e75e6c
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9



set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode NativeProgramEncoding NativeFixedTranscript
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P Q : CCZGlobalPreparationLayout v depth ambient before after)

/-- The original native feedback has the same strict acceptance and
updates when its physical placements and every kept packet pad agree. -/
theorem roundAdvance_eq_of_retainedKeys
    (hPlace : P.place = Q.place)
    (hP : ∀ k ∈ P.keys,k.length ≤ 2) (hQ : ∀ k ∈ Q.keys,k.length ≤ 2)
    (hPad : ∀ a, P.originalPacketPad a hP = Q.originalPacketPad a hQ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v))
    (orders : List Bool) (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v) :
    P.roundAdvance split tracks node first π orders hP k raw s =
      Q.roundAdvance split tracks node first π orders hQ k raw s := by
  have hLive (a : CCZTreePacket depth) (z : NativeCCZKeyState v) :
      P.liveTreePad hP z a = Q.liveTreePad hQ z a := by
    unfold liveTreePad
    rw [hPlace,hPad]
  let A {reads writes : ℕ} (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth) :=
    P.typedPacketContext read write hP
  let B {reads writes : ℕ} (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth) :=
    Q.typedPacketContext read write hQ
  have hRead {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :
      (A r w).read = (B r w).read :=
    congrArg (CCZTreeNode.placePackets r) hPlace
  have hWrite {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :
      (A r w).write = (B r w).write :=
    congrArg (CCZTreeNode.placePackets w) hPlace
  have hReadKeys {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth)
      (w : Fin writes ↪ CCZTreePacket depth) (z : NativeCCZKeyState v) :
      (A r w).readKeys z = (B r w).readKeys z :=
    funext fun i => hLive (r i) z
  have hWriteKeys {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth)
      (w : Fin writes ↪ CCZTreePacket depth) (z : NativeCCZKeyState v) :
      (A r w).writeKeys z = (B r w).writeKeys z :=
    funext fun i => hLive (w i) z
  have hStatic {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth)
      (w : Fin writes ↪ CCZTreePacket depth) (patch : RegisterKeys v reads → Option (RegisterKeys v writes)) :
      (A r w).applyPatch s (patch ((A r w).readKeys s)) =
      (B r w).applyPatch s (patch ((B r w).readKeys s)) := by
    unfold NativeCCZPlacedUse.applyPatch
    rw [hWrite,hReadKeys]
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  unfold roundAdvance
  cases cczDistillationRoundAt k with
  | outerEncoder =>
    exact hStatic (cczEncoderPacket node) (cczEncoderPacket node) (fun p => some (runThreeBlockCnotKeys outerEncoderGates p))
  | use i stage =>
    let r := node.readRole member split tracks i stage
    let w := (finCongr (cczUseWriteRoleCount_eq tracks i stage).symm).toEmbedding.trans (node.updateRole member tracks i stage)
    let g := cczUseControlGroup stage
    let abs := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let bit := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    exact nativeCCZUseAdvance_eq_of_placements_keys split tracks π s raw bit order cell stage (A r w) (B r w)
      (hRead r w) (hWrite r w) (hReadKeys r w) (hWriteKeys r w)
  | syndrome =>
    exact hStatic (node.syndromePacket member) (node.decoderInputPacket member)
      (fun p => nativeCCZAuthenticatedSyndromeKeys π p raw)
  | outerDecoder =>
    exact hStatic (node.decoderInputPacket member) (node.decoderInputPacket member)
      (fun p => some (runThreeBlockCnotKeys outerDecoderGates p))
  | decoderH j =>
    exact hStatic (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j)
      (fun p => nativeCCZAuthenticatedHKeys π p 0 1 (p 2) raw)

end CCZGlobalPreparationLayout

namespace NativeCCZRun

variable {v depth ambient : ℕ} (R T : NativeCCZRun v depth ambient)

/-- The information from the original post-Four bank seen by Section 10.
It records actual packet placements, CCZ leaf pads, authenticated
auxiliary root pads, the trap permutation and private gadget orders. -/
structure RetainedKeysEq : Prop where
  jobs : R.jobs = T.jobs
  perm : R.π = T.π
  orders : R.orders = T.orders
  packet : ∀ (i : ℕ) (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length),
    let P := R.rootAt ⟨i,hi⟩
    let Q := T.rootAt ⟨i,hj⟩
    P.layout.place = Q.layout.place ∧
      ∀ a, P.layout.originalPacketPad a P.keyDigits = Q.layout.originalPacketPad a Q.keyDigits

private theorem retainedRoot_position (hJobs : R.jobs = T.jobs) (i : ℕ)
    (hi : i < (cczRootJobIndices R.jobs).length) (hj : i < (cczRootJobIndices T.jobs).length) :
    (R.rootAt ⟨i,hi⟩).before.length = (T.rootAt ⟨i,hj⟩).before.length := by
  rw [(R.rootAt ⟨i,hi⟩).prefixLength,(T.rootAt ⟨i,hj⟩).prefixLength]
  exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
    ((congrArg (fun jobs => (cczRootJobIndices jobs)[i]?) hJobs).trans (List.getElem?_eq_getElem hj)))

theorem RetainedKeysEq.horizon {R T : NativeCCZRun v depth ambient} (h : R.RetainedKeysEq T) :
    R.horizon = T.horizon := by
  unfold NativeCCZRun.horizon nodes
  rw [h.jobs]

private theorem roundAdvance_eq_on_sameRoot {before after before' after' : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (hJob : cczGlobalJobs depth before after = cczGlobalJobs depth before' after') (hPos : before.length = before'.length)
    (hPlace : P.place = Q.place) (hP : ∀ k ∈ P.keys,k.length ≤ 2) (hQ : ∀ k ∈ Q.keys,k.length ≤ 2)
    (hPad : ∀ a, P.originalPacketPad a hP = Q.originalPacketPad a hQ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth)
    (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v) :
    P.roundAdvance split tracks node first π orders hP k raw s =
      Q.roundAdvance split tracks node first π orders hQ k raw s := by
  obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJob hPos
  exact P.roundAdvance_eq_of_retainedKeys Q hPlace hP hQ hPad split tracks node first π orders k raw s

theorem RetainedKeysEq.advance {R T : NativeCCZRun v depth ambient} (h : R.RetainedKeysEq T)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (r : ℕ) (raw : Str) (s : NativeCCZKeyState v) :
    R.advance split tracks r raw s = T.advance split tracks r raw s := by
  by_cases hr : r < R.horizon
  · have ht : r < T.horizon := h.horizon ▸ hr
    let a := cczDistillationRoundAddress depth r
    let P := R.rootAt ⟨a.1,(R.address_bounds r hr).1⟩
    let Q := T.rootAt ⟨a.1,(T.address_bounds r ht).1⟩
    obtain ⟨hPlace,hPad⟩ := h.packet a.1 (R.address_bounds r hr).1 (T.address_bounds r ht).1
    unfold NativeCCZRun.advance
    rw [dif_pos hr,dif_pos ht]
    change P.layout.roundAdvance split tracks (R.nodeAt r hr) (a.1*cczDistillationNodes depth)
      R.π R.orders P.keyDigits (R.localRound r hr) raw s =
        Q.layout.roundAdvance split tracks (R.nodeAt r hr) (a.1*cczDistillationNodes depth)
          T.π T.orders Q.keyDigits (R.localRound r hr) raw s
    rw [← h.perm,← h.orders]
    exact roundAdvance_eq_on_sameRoot P.layout Q.layout (P.jobsEq.symm.trans (h.jobs.trans Q.jobsEq))
      (R.retainedRoot_position T h.jobs a.1 _ _) hPlace P.keyDigits Q.keyDigits hPad split tracks _ _ _ _ _ _ _
  · have ht : ¬r < T.horizon := h.horizon ▸ hr
    simp only [NativeCCZRun.advance,dif_neg hr,dif_neg ht]

/-- The actual original suffix guards and retained decoder state are
identical after replacing spent Four keys while keeping the live bank. -/
theorem RetainedKeysEq.stateAt {R T : NativeCCZRun v depth ambient} (h : R.RetainedKeysEq T)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (first cap : ℕ)
    (left right : Transcript) (hLen : left.length = right.length)
    (hRaw : ∀ j, first ≤ j → ((left.getD j ([],[])).2.take cap) = ((right.getD j ([],[])).2.take cap)) :
    R.stateAt split tracks first cap left = T.stateAt split tracks first cap right := by
  rw [R.stateAt_congr_report_suffix split tracks first cap left right hLen hRaw]
  have hNodes : R.nodes = T.nodes := by unfold nodes; rw [h.jobs]
  have hStep (r : ℕ) (raw : Str) : R.advance split tracks r raw = T.advance split tracks r raw :=
    funext (h.advance split tracks r raw)
  simp only [NativeCCZRun.stateAt,h.horizon,hNodes,hStep]

/-- The physical original CCZ command is determined by the retained
bank and original replay state. -/
theorem RetainedKeysEq.command {R T : NativeCCZRun v depth ambient} (h : R.RetainedKeysEq T)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (r gates reports : ℕ) (hr : r < R.horizon) (ht : r < T.horizon) (s : NativeCCZKeyState v) :
    R.command split tracks r gates reports hr s = T.command split tracks r gates reports ht s := by
  let a := cczDistillationRoundAddress depth r
  let P := R.rootAt ⟨a.1,(R.address_bounds r hr).1⟩
  let Q := T.rootAt ⟨a.1,(T.address_bounds r ht).1⟩
  have hPlace := (h.packet a.1 (R.address_bounds r hr).1 (T.address_bounds r ht).1).1
  let node := R.nodeAt r hr
  let k := R.localRound r hr
  let members : CCZPublicMembers depth := cczStateMembers (a.1*cczDistillationNodes depth) s.verifierState
  have hEval : P.layout.roundEval split tracks node members k = Q.layout.roundEval split tracks node members k := by
    let compare {before after before' after' : List PreparationTreeKind}
        (L : CCZGlobalPreparationLayout v depth ambient before after)
        (M : CCZGlobalPreparationLayout v depth ambient before' after')
        (hJob : cczGlobalJobs depth before after = cczGlobalJobs depth before' after')
        (hAt : before.length = before'.length) (h : L.place = M.place) :
        L.roundEval split tracks node members k = M.roundEval split tracks node members k := by
      obtain ⟨rfl,rfl⟩ := cczGlobalJobs_split_eq hJob hAt
      exact L.roundEval_eq_of_place M h split tracks node members k
    exact compare P.layout Q.layout (P.jobsEq.symm.trans (h.jobs.trans Q.jobsEq))
      (R.retainedRoot_position T h.jobs a.1 _ _) hPlace
  have hEncode {E F : EvalCircuit} (e : E = F) (he : E.N ≤ ambient) (hf : F.N ≤ ambient) :
      evalProgram ambient gates reports E he = evalProgram ambient gates reports F hf := by subst F; rfl
  exact hEncode hEval _ _

end NativeCCZRun

end QSampVerif.TriorthogonalCCZ


