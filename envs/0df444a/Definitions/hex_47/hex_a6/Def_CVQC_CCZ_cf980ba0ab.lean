-- Prove2me | Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
-- name    : CVQC_CCZ_cf980ba0ab
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:04:06.927794+00:00
-- url     : https://prove2.me/theorems/47a64608-8423-5469-a934-e5e32cd21623
-- title:
--   CCZ Chronological State and Record Paths
-- statement:
--   Expresses chronological CCZ paths and report folds using the literal replay identities. Strict node report arrays determine the original post-preparation controller.
--
--   The corresponding Lean sources are [Lem_QSampVerif_ProtocolCCZChronologicalStatePath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZChronologicalStatePath.lean), [Lem_QSampVerif_CCZNativeOriginalPhysicalRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPhysicalRecord.lean), [Lem_QSampVerif_ProtocolCCZCarryNodePaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZCarryNodePaths.lean), [Lem_QSampVerif_ProtocolCCZLiteralRecordFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralRecordFold.lean), [Lem_QSampVerif_ProtocolCCZActualStrictPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZActualStrictPath.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZChronologicalStatePath.lean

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

import Definitions.hex_82.hex_af.Def_CVQC_CCZLiteralNodeReplay
import Definitions.hex_c6.hex_a5.Def_CVQC_CCZChronologicalWeights


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZChronologicalStatePath


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity

/-- Concatenate the physical node states along the actual CCZ clock.
The carried state is shared at each original node boundary. -/
theorem literalChronologicalStatePath {v depth ambient reports : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (raw : Fin R.horizon → Qubits reports)
    (boundary : Fin (R.nodes+1) → NativeCCZKeyState v)
    (nodePath : Fin R.nodes → Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (hGlue : ∀ i, nodePath i 0 = boundary i.castSucc ∧ nodePath i 154 = boundary i.succ)
    (hSteps : ∀ (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds),
      let r : Fin R.horizon := finProdFinEquiv (i,k)
      R.advance split tracks r.val (List.ofFn (raw r)) (nodePath i k.castSucc) = some (nodePath i k.succ)) :
    ∃ trace : ℕ → NativeCCZKeyState v, trace 0 = boundary 0 ∧ trace R.horizon = boundary (Fin.last R.nodes) ∧
      (∀ i k, trace (finProdFinEquiv (i,k) : Fin R.horizon).val = nodePath i k.castSucc) ∧
      ∀ r : Fin R.horizon, R.advance split tracks r.val (List.ofFn (raw r)) (trace r.val) = some (trace (r.val+1)) := by
  classical
  let e : Fin R.nodes × Fin cczDistillationNodeRounds ≃ Fin R.horizon := finProdFinEquiv
  let trace (r : ℕ) := if h : r < R.horizon then
    let a := e.symm ⟨r,h⟩
    nodePath a.1 a.2.castSucc
    else boundary (Fin.last R.nodes)
  have hFinish : trace R.horizon = boundary (Fin.last R.nodes) := dif_neg (Nat.lt_irrefl _)
  have hAt (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
      trace (e (i,k)).val = nodePath i k.castSucc := by
    unfold trace
    rw [dif_pos (e (i,k)).isLt,show (⟨(e (i,k)).val,(e (i,k)).isLt⟩ : Fin R.horizon) = e (i,k) from rfl,
      e.symm_apply_apply]
  have hInit : trace 0 = boundary 0 := by
    by_cases h : 0 < R.nodes
    · let i : Fin R.nodes := ⟨0,h⟩
      let k : Fin cczDistillationNodeRounds := ⟨0,by decide⟩
      exact (hAt i k).trans (hGlue i).1
    · have hZero : R.nodes = 0 := Nat.eq_zero_of_not_pos h
      have hHorizon : R.horizon = 0 := by unfold NativeCCZRun.horizon; rw [hZero,Nat.zero_mul]
      have hLast : Fin.last R.nodes = (0 : Fin (R.nodes+1)) := Fin.ext hZero
      exact (hHorizon ▸ hFinish).trans (congrArg boundary hLast)
  have hStepEnd (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
      trace ((e (i,k)).val+1) = nodePath i k.succ := by
    by_cases hk : k.val+1 < cczDistillationNodeRounds
    · let t : Fin cczDistillationNodeRounds := ⟨k.val+1,hk⟩
      have ht : (e (i,t)).val = (e (i,k)).val+1 := by
        change (k.val+1)+cczDistillationNodeRounds*i.val = k.val+cczDistillationNodeRounds*i.val+1
        omega
      exact (ht ▸ hAt i t).trans (congrArg (nodePath i) (Fin.ext rfl))
    · have hk' : k.val+1 = cczDistillationNodeRounds := Nat.le_antisymm k.isLt (Nat.le_of_not_gt hk)
      have hLast : k.succ = 154 := Fin.ext (show k.val+1 = 154 from hk')
      rw [hLast,(hGlue i).2]
      have hTime : (e (i,k)).val+1 = (i.val+1)*cczDistillationNodeRounds := by
        calc
          _ = (k.val+1)+cczDistillationNodeRounds*i.val := Nat.add_right_comm ..
          _ = cczDistillationNodeRounds+cczDistillationNodeRounds*i.val := congrArg (·+_) hk'
          _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm i.val,Nat.add_comm]
      by_cases hi : i.val+1 < R.nodes
      · let j : Fin R.nodes := ⟨i.val+1,hi⟩
        let t : Fin cczDistillationNodeRounds := ⟨0,by decide⟩
        have hNext : (e (j,t)).val = (e (i,k)).val+1 := by
          rw [hTime]
          change 0+cczDistillationNodeRounds*(i.val+1) = _
          rw [Nat.zero_add,Nat.mul_comm]
        rw [← hNext,hAt]
        exact (hGlue j).1.trans (congrArg boundary (Fin.ext rfl))
      · have hi' : i.val+1 = R.nodes := Nat.le_antisymm i.isLt (Nat.le_of_not_gt hi)
        rw [hTime,hi']
        change trace R.horizon = _
        exact hFinish.trans (congrArg boundary (Fin.ext hi'.symm))
  refine ⟨trace,hInit,hFinish,hAt,?_⟩
  intro r
  let a := e.symm r
  have hR : e a = r := e.apply_symm_apply r
  rw [← hR,hAt,hStepEnd]
  exact hSteps a.1 a.2

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalPhysicalRecord


set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeEvalProgram TrapCode CCZInjection Distillation

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Render the canonical physical report records of one node, using
only the member decisions available at each literal command. -/
theorem originalNodeRecords_of_state {gates reports : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (first : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (state : Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v) (raw : OriginalNodeRecords v)
    (hGates : 195*(3*7^v) ≤ gates)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hKnown : ∀ (i : Fin 14) (k : Fin 10) g, (cczUseControlCut g).val ≤ k.val →
      cczStateMembers first (state (useNodeRound i k).castSucc).verifierState node i g = member node i g)
    (hInputs : ∀ (i : Fin 14) (k : Fin 10) r, node.useInputPacket
      (cczStateMembers first (state (useNodeRound i k).castSucc).verifierState) i r = node.useInputPacket member i r)
    (hStatic : ∀ (k : Fin cczDistillationNodeRounds), 141 ≤ k.val →
      cczStateMembers first (state k.castSucc).verifierState node = member node) :
    ∃ record : Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports,
      (∀ k, (record k).circuit = P.roundEval split tracks node (cczStateMembers first (state k.castSucc).verifierState) k ∧
        (record k).reply = originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k) ∧
      ∀ ψ, (List.ofFn record).foldl sharedEvalCoreStep ψ = P.projectPlacedNode node member split tracks raw.1 raw.2.1 raw.2.2 ψ := by
  let actual (k : Fin cczDistillationNodeRounds) : CCZPublicMembers depth := cczStateMembers first (state k.castSucc).verifierState
  have hGate (k : Fin cczDistillationNodeRounds) : (P.roundEval split tracks node (actual k) k).circ.flatten.length ≤ gates :=
    (P.roundEval_capacity split tracks node (actual k) k).1.trans hGates
  let record (k : Fin cczDistillationNodeRounds) : SharedEvalRecord ambient gates reports :=
    ⟨P.roundEval split tracks node (actual k) k,(P.roundEval_wires split tracks node (actual k) k).le,hGate k,
      originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k⟩
  refine ⟨record,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro ψ
  rw [List.ofFn_eq_map]
  exact P.originalNodeSharedPath node member actual split tracks raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell hGate
    hInputs hKnown hStatic ψ

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZCarryNodePaths


set_option autoImplicit false
set_option maxHeartbeats 220000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval

/-- Choose each strict node path from the state left by the preceding
node, carrying the live-pad invariant at every actual ledger boundary. -/
theorem carryNodePaths {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (ready : Fin (R.nodes+1) → NativeCCZKeyState v → Prop)
    (good : Fin R.nodes → (Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v) → Prop)
    (initial : NativeCCZKeyState v) (hInitial : ready 0 initial)
    (hNode : ∀ i s, ready i.castSucc s → ∃ path,
      path 0 = s ∧ ready i.succ (path 154) ∧ good i path) :
    ∃ (boundary : Fin (R.nodes+1) → NativeCCZKeyState v)
      (nodePath : Fin R.nodes → Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v),
      boundary 0 = initial ∧ (∀ i, ready i (boundary i)) ∧
      ∀ j, nodePath j 0 = boundary j.castSucc ∧ nodePath j 154 = boundary j.succ ∧ good j (nodePath j) := by
  classical
  let S (i : Fin (R.nodes+1)) := {s // ready i s}
  let select (i : Fin R.nodes) (s : S i.castSucc) :=
    (hNode i s.val s.property).choose
  let next (i : Fin R.nodes) (s : S i.castSucc) : S i.succ :=
    ⟨select i s 154,(hNode i s.val s.property).choose_spec.2.1⟩
  let carry : ∀ i, S i := Fin.induction ⟨initial,hInitial⟩ next
  let path (i : Fin R.nodes) := select i (carry i.castSucc)
  have hNext (i : Fin R.nodes) : carry i.succ = next i (carry i.castSucc) := Fin.induction_succ _ _ _
  refine ⟨fun i => (carry i).val,path,rfl,fun i => (carry i).property,?_⟩
  intro i
  have hSelected := (hNode i (carry i.castSucc).val (carry i.castSucc).property).choose_spec
  exact ⟨hSelected.1,(congrArg Subtype.val (hNext i)).symm,hSelected.2.2⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralRecordFold


set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram

/-- The original flat physical records enumerate exactly the node
blocks in verifier order and the literal operation order within each. -/
theorem literalNodeRecordList {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (record : Fin R.nodes → Fin cczDistillationNodeRounds → Word) :
    List.ofFn ((R.literalNodeReplyTable Word).symm record) =
      (List.ofFn fun i => List.ofFn (record i)).flatten := by
  let row : Fin (R.nodes*cczDistillationNodeRounds) → Word := (R.literalNodeReplyTable Word).symm record
  change List.ofFn row = _
  rw [List.ofFn_mul row]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext k
  let j : Fin R.horizon := finProdFinEquiv (i,k)
  have hAt : j.val = i.val*cczDistillationNodeRounds+k.val := by
    change k.val+cczDistillationNodeRounds*i.val = _
    ac_rfl
  have hLt : i.val*cczDistillationNodeRounds+k.val < R.horizon := hAt ▸ j.isLt
  change row (⟨i.val*cczDistillationNodeRounds+k.val,hLt⟩ : Fin R.horizon) = record i k
  have h := congrFun (congrFun ((R.literalNodeReplyTable Word).apply_symm_apply record) i) k
  have hRow : row j = record i k := by simpa only [literalNodeReplyTable_apply] using h
  exact (congrArg row (Fin.ext hAt.symm)).trans hRow

/-- Complete original CCZ report paths apply the physical node projectors
in chronological order at the original ambient width. -/
theorem literalNodeRecordFold {v depth ambient gates reports : ℕ} (R : NativeCCZRun v depth ambient)
    (record : Fin R.nodes → Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports)
    (ψ : QState ambient) :
    (List.ofFn ((R.literalNodeReplyTable (SharedEvalRecord ambient gates reports)).symm record)).foldl sharedEvalCoreStep ψ =
      (List.finRange R.nodes).foldl (fun φ i => (List.ofFn (record i)).foldl sharedEvalCoreStep φ) ψ := by
  rw [R.literalNodeRecordList,List.ofFn_eq_map,← List.flatMap_def,List.foldl_flatMap]

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZActualStrictPath


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding TriorthogonalCCZ

attribute [local irreducible] protocolScale

/-- A strict array of original CCZ replies determines the actual
verifier command at each round and accepts at the same final state. -/
theorem protocolOriginalCCZController_literalReports {v depth : ℕ}
    {prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hFit : ProtocolSharedEvalFits V Pprep) (lam : ℕ) (C : TargetCircuit) (tape : Str) (past full : Transcript)
    (R : NativeCCZRun v depth (Pprep lam C).n) (hPrefix : past <+: full) (hTime : full.length = past.length+R.horizon) :
    let x := commonInput lam C
    let core := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let read (q : Transcript) := R.stateAt split tracks past.length cap q
    (∀ q, past <+: q → prior.output (prior.view x tape q) = (read q).map (fun _ => []) ∧
      ∀ h : q.length-past.length < R.horizon,
        V.next (V.view x tape q) = ((read q).map (R.command split tracks (q.length-past.length) gates reports h)).getD []) →
    ∀ (raw : Fin R.horizon → Qubits reports) (trace : ℕ → NativeCCZKeyState v)
      (record : Fin R.horizon → SharedEvalRecord core gates reports),
    trace 0 = NativeCCZKeyState.initial core R.nodes →
    (∀ j : Fin R.horizon, (full[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw j))) →
    (∀ j : Fin R.horizon, R.advance split tracks j.val (List.ofFn (raw j)) (trace j.val) = some (trace (j.val+1))) →
    (∀ j : Fin R.horizon, (record j).reply = raw j ∧ R.command split tracks j.val gates reports j.isLt (trace j.val) =
      evalProgram core gates reports (record j).circuit (record j).dataFits) →
    prior.output (prior.view x tape full) = some [] ∧ read full = some (trace R.horizon) ∧
    ∀ j : Fin R.horizon, (record j).reply = raw j ∧
      (V.next (V.view x tape (full.take (past.length+j.val)))).take cap =
        evalProgram core gates reports (record j).circuit (record j).dataFits := by
  intro x core gates reports cap read hController raw trace record hInit hWords hStep hCommand
  have hPath := R.stateAt_literal_path split tracks past.length cap reports R.horizon full raw trace
    hTime.ge le_rfl (hFit lam C).2.2 hInit hWords hStep
  have hState : read full = some (trace R.horizon) := by
    have h := hPath R.horizon le_rfl
    rw [← hTime,List.take_length] at h
    exact h
  have hOut := (hController full hPrefix).1
  rw [hState] at hOut
  refine ⟨hOut,hState,?_⟩
  intro j
  let k := past.length+j.val
  let prefix' := full.take k
  have hLength : prefix'.length = k := by
    change (full.take k).length = k
    rw [List.length_take,Nat.min_eq_left]
    rw [hTime]
    exact Nat.add_le_add_left j.isLt.le _
  have hPrior : past <+: prefix' := by
    apply List.prefix_iff_eq_take.mpr
    change past = (full.take k).take past.length
    rw [List.take_take,Nat.min_eq_left (Nat.le_add_right ..)]
    exact List.prefix_iff_eq_take.mp hPrefix
  have hRelative : prefix'.length-past.length = j.val := by rw [hLength]; exact Nat.add_sub_cancel_left ..
  have hRound : prefix'.length-past.length < R.horizon := hRelative.symm ▸ j.isLt
  have hNext := (hController prefix' hPrior).2 hRound
  have hPrefixState : read prefix' = some (trace j.val) := hPath j.val j.isLt.le
  rw [hPrefixState,Option.map_some,Option.getD_some] at hNext
  have hAt (m : ℕ) (hm : m < R.horizon) (h : m = j.val) :
      R.command split tracks m gates reports hm (trace j.val) = R.command split tracks j.val gates reports j.isLt (trace j.val) := by
    subst m
    rfl
  have hMsg := hNext.trans ((hAt _ hRound hRelative).trans (hCommand j).2)
  refine ⟨(hCommand j).1,?_⟩
  rw [hMsg]
  exact hFit.takeProgram lam C (record j).circuit (record j).dataFits

end QSampVerif.HNTest.NativeMeasurement

end


