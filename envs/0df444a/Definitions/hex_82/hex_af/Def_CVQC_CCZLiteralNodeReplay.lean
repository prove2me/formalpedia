-- Prove2me | Definitions.hex_82.hex_af.Def_CVQC_CCZLiteralNodeReplay
-- name    : CVQC_CCZLiteralNodeReplay
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:03:43.278336+00:00
-- url     : https://prove2.me/theorems/82af1d77-24d7-5a54-aed9-bdf40e5f674b
-- title:
--   CCZ Literal Node Replay
-- statement:
--   Reconstructs each original CCZ verifier clock slot, padded node reply, decoder replay, and disclosure stage from the literal roster and physical report path. Equal serialized rosters induce the same key and round advancement.
--
--   The corresponding Lean sources are [Lem_QSampVerif_ProtocolCCZLiteralRosterReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralRosterReplay.lean), [Lem_QSampVerif_ProtocolCCZLiteralRootSlot](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralRootSlot.lean), [Lem_QSampVerif_CCZNativeOriginalNodePhysical](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePhysical.lean), [Lem_QSampVerif_ProtocolCCZLiteralReplyTable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralReplyTable.lean), [Lem_QSampVerif_CCZNativeOriginalRawRender](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalRawRender.lean), [Lem_QSampVerif_ProtocolCCZLiteralDecoderReverse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralDecoderReverse.lean), [Lem_QSampVerif_ProtocolCCZChronologicalReportMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZChronologicalReportMass.lean), [Lem_QSampVerif_ProtocolCCZDisclosureController](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZDisclosureController.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralRosterReplay.lean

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

import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralRosterReplay


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ

private theorem NativeRosterKeyOrigin.cvqcPrivate1_heq_of_fields {v : ℕ} {a b : List Str}
    (x : NativeRosterKeyOrigin v a) (y : NativeRosterKeyOrigin v b) (hBank : a = b)
    (hKind : x.kind = y.kind) (hFirst : x.first = y.first) (hHeight : x.height = y.height)
    (hJob : x.job.val = y.job.val) (hRow : x.row.val = y.row.val) : HEq x y := by
  subst b
  have hJ : x.job = y.job := Fin.ext hJob
  have hB : x.bank = y.bank := distillationKeyRecords_injective
    (x.jobRecord.symm.trans ((congrArg (fun j : Fin a.length => a[j]) hJ).trans y.jobRecord))
  cases x
  cases y
  dsimp only at hKind hFirst hHeight hJ hRow hB
  subst_vars
  have hR : _ := Fin.ext hRow
  cases hR
  rfl

private theorem NativeRosterKeyOrigin.cvqcPrivate1_heq_of_code {v : ℕ} {a b : List Str}
    (x : NativeRosterKeyOrigin v a) (y : NativeRosterKeyOrigin v b) (hBank : a = b) (hCode : x.code = y.code) :
    HEq x y := by
  have h := HNTest.tup_inj hCode
  change [x.kind.code,unary x.first,unary (4^x.height),unary x.job.val,unary x.row.val] =
    [y.kind.code,unary y.first,unary (4^y.height),unary y.job.val,unary y.row.val] at h
  simp only [List.cons.injEq,and_true] at h
  obtain ⟨hKind,hFirst,hHeight,hJob,hRow⟩ := h
  have hKindInj : Function.Injective PreparationTreeKind.code := by
    intro k l
    cases k <;> cases l <;> decide
  have hUnary : Function.Injective unary := by
    intro m n hm
    simpa only [unary,List.length_replicate] using congrArg List.length hm
  exact x.cvqcPrivate1_heq_of_fields y hBank (hKindInj hKind) (hUnary hFirst)
    (Nat.pow_right_injective (show 2 ≤ 4 by decide) (hUnary hHeight)) (hUnary hJob) (hUnary hRow)

namespace TriorthogonalCCZ.CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P Q : CCZGlobalPreparationLayout v depth ambient before after)

/-- Equal serialized banks give the same original key at each tree
packet address, with only the dependent roster index transported. -/
theorem originalPacketKey_heq (hRoster : P.roster = Q.roster) (p : CCZTreePacket depth)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2) :
    HEq (P.originalPacketKey p hP) (Q.originalPacketKey p hQ) :=
  NativeRosterKeyOrigin.cvqcPrivate1_heq_of_code _ _ hRoster ((P.originalPacketKey_code p hP).trans (Q.originalPacketKey_code p hQ).symm)

private theorem cvqcPrivate1_chart_heq_of_fields {reads writes : ℕ} {a b : List Str}
    (x : NativeCCZPlacedUse v reads writes ambient a) (y : NativeCCZPlacedUse v reads writes ambient b)
    (hRoster : a = b) (hRead : x.read = y.read) (hWrite : x.write = y.write)
    (hr : ∀ r, HEq (x.readOrigin r) (y.readOrigin r)) (hw : ∀ r, HEq (x.writeOrigin r) (y.writeOrigin r)) : HEq x y := by
  subst b
  have hR : x.readOrigin = y.readOrigin := funext fun r => eq_of_heq (hr r)
  have hW : x.writeOrigin = y.writeOrigin := funext fun r => eq_of_heq (hw r)
  cases x
  cases y
  dsimp only at hRead hWrite hR hW
  subst_vars
  rfl

private theorem cvqcPrivate1_typedPacketContext_heq {reads writes : ℕ} (hRoster : P.roster = Q.roster)
    (read : Fin reads ↪ CCZTreePacket depth) (write : Fin writes ↪ CCZTreePacket depth)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2) :
    HEq (P.typedPacketContext read write hP) (Q.typedPacketContext read write hQ) := by
  have hPlace := P.place_eq_of_roster Q hRoster
  exact cvqcPrivate1_chart_heq_of_fields _ _ hRoster (congrArg (CCZTreeNode.placePackets read) hPlace)
    (congrArg (CCZTreeNode.placePackets write) hPlace)
    (fun r => P.originalPacketKey_heq Q hRoster (read r) hP hQ)
    (fun r => P.originalPacketKey_heq Q hRoster (write r) hP hQ)

private theorem cvqcPrivate1_chart_eval_congr {reads writes : ℕ} {a b : List Str}
    (x : NativeCCZPlacedUse v reads writes ambient a) (y : NativeCCZPlacedUse v reads writes ambient b)
    (hRoster : a = b) (h : HEq x y)
    (eval : ∀ {roster}, NativeCCZPlacedUse v reads writes ambient roster → Option (NativeCCZKeyState v)) :
    eval x = eval y := by
  subst b
  exact congrArg (@eval a) (eq_of_heq h)

/-- Literal replies replay identically on every physical realization of
the serialized preparation roster for a given root. -/
theorem roundAdvance_eq_of_roster (hRoster : P.roster = Q.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hP : ∀ k ∈ P.keys, k.length ≤ 2) (hQ : ∀ k ∈ Q.keys, k.length ≤ 2)
    (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v) :
    P.roundAdvance split tracks node first π orders hP k raw s =
    Q.roundAdvance split tracks node first π orders hQ k raw s := by
  let member : CCZPublicMembers depth := cczStateMembers first s.verifierState
  unfold CCZGlobalPreparationLayout.roundAdvance
  cases cczDistillationRoundAt k with
  | outerEncoder =>
    exact cvqcPrivate1_chart_eval_congr _ _ hRoster (P.cvqcPrivate1_typedPacketContext_heq Q hRoster (cczEncoderPacket node) (cczEncoderPacket node) hP hQ)
      (fun chart => chart.applyPatch s (some (runThreeBlockCnotKeys outerEncoderGates (chart.readKeys s))))
  | use i stage =>
    let g := cczUseControlGroup stage
    let abs := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let bit := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    have hCharts := P.cvqcPrivate1_typedPacketContext_heq Q hRoster (node.readRole member split tracks i stage)
      ((finCongr (cczUseWriteRoleCount_eq tracks i stage).symm).toEmbedding.trans (node.updateRole member tracks i stage)) hP hQ
    exact cvqcPrivate1_chart_eval_congr _ _ hRoster hCharts
      (fun chart => nativeCCZUseAdvance split tracks π s raw bit order cell stage chart)
  | syndrome =>
    exact cvqcPrivate1_chart_eval_congr _ _ hRoster (P.cvqcPrivate1_typedPacketContext_heq Q hRoster
      (node.syndromePacket member) (node.decoderInputPacket member) hP hQ)
      (fun chart => chart.applyPatch s (nativeCCZAuthenticatedSyndromeKeys π (chart.readKeys s) raw))
  | outerDecoder =>
    exact cvqcPrivate1_chart_eval_congr _ _ hRoster (P.cvqcPrivate1_typedPacketContext_heq Q hRoster
      (node.decoderInputPacket member) (node.decoderInputPacket member) hP hQ)
      (fun chart => chart.applyPatch s (some (runThreeBlockCnotKeys outerDecoderGates (chart.readKeys s))))
  | decoderH j =>
    exact cvqcPrivate1_chart_eval_congr _ _ hRoster (P.cvqcPrivate1_typedPacketContext_heq Q hRoster
      (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j) hP hQ)
      (fun chart => chart.applyPatch s (nativeCCZAuthenticatedHKeys π (chart.readKeys s) 0 1 (chart.readKeys s 2) raw))

end TriorthogonalCCZ.CCZGlobalPreparationLayout

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralRootSlot


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval NativeProgramEncoding

private theorem cvqcPrivate2_evalProgram_eq_of_circuit_eq (ambient gates reports : ℕ) {E F : EvalCircuit}
    (h : E = F) (hE : E.N ≤ ambient) (hF : F.N ≤ ambient) :
    evalProgram ambient gates reports E hE = evalProgram ambient gates reports F hF := by
  subst F
  rfl

/-- The verifier clock at a root, bottom-up node and local operation
reports exactly that address in the original global scheduler. -/
theorem literalNodeSlot {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (k : Fin cczDistillationNodeRounds) :
    let ordinal := j.val*cczDistillationNodes depth+(cczTreeNodeOrdinal node).val
    let round := ordinal*cczDistillationNodeRounds+k.val
    ∃ h : round < R.horizon, cczDistillationRoundAddress depth round = (j.val,(cczTreeNodeOrdinal node).val,k.val) ∧
      R.nodeAt round h = node ∧ R.localRound round h = k := by
  intro ordinal round
  let width := cczDistillationNodes depth
  let inner := cczTreeNodeOrdinal node
  have hInner : inner.val < width := inner.isLt
  have hN : 0 < width := Nat.zero_lt_of_lt hInner
  have hW : 0 < cczDistillationNodeRounds := by decide
  have hOrdinal : ordinal < R.nodes := by
    calc
      ordinal < j.val*width+width := Nat.add_lt_add_left inner.isLt _
      _ = (j.val+1)*width := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ R.nodes := Nat.mul_le_mul_right _ j.isLt
  have hRound : round < R.horizon := by
    calc
      round < ordinal*cczDistillationNodeRounds+cczDistillationNodeRounds := Nat.add_lt_add_left k.isLt _
      _ = (ordinal+1)*cczDistillationNodeRounds := by
        simpa only [Nat.one_mul] using (Nat.add_mul ordinal 1 cczDistillationNodeRounds).symm
      _ ≤ R.horizon := Nat.mul_le_mul_right _ hOrdinal
  have hRoundSum : round = k.val+cczDistillationNodeRounds*ordinal := by unfold round; ac_rfl
  have hOrdinalSum : ordinal = inner.val+width*j.val := by unfold ordinal width inner; ac_rfl
  have hAddress : cczDistillationRoundAddress depth round = (j.val,inner.val,k.val) := by
    unfold cczDistillationRoundAddress
    change (round/cczDistillationNodeRounds/width,round/cczDistillationNodeRounds%width,round%cczDistillationNodeRounds) = _
    rw [hRoundSum]
    simp only [Nat.add_mul_div_left _ _ hW,Nat.div_eq_of_lt k.isLt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt,Nat.zero_add]
    rw [hOrdinalSum]
    simp only [Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt hInner,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hInner,Nat.zero_add]
  refine ⟨hRound,hAddress,?_,?_⟩
  · apply cczTreeNodeOrdinal_injective depth
    apply Fin.ext
    rw [R.nodeAt_ordinal,hAddress]
  · apply Fin.ext
    exact congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hAddress

/-- Evaluate a literal original CCZ round on the canonical layout at
its absolute root slot. The emitted command and reply update both use
that same realization of the authenticated bank. -/
theorem literalRootSlot {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (r : ℕ) (hr : r < R.horizon) (raw : Str) (s : NativeCCZKeyState v)
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (hJobs : R.jobs = cczGlobalJobs depth before after) (hRoster : P.roster = R.roster)
    (hDigits : ∀ d ∈ P.keys, d.length ≤ 2) :
    let a := cczDistillationRoundAddress depth r
    let node := R.nodeAt r hr
    let k := R.localRound r hr
    before.length = (cczRootJobIndices R.jobs)[a.1]'(R.address_bounds r hr).1 →
    R.advance split tracks r raw s = P.roundAdvance split tracks node (a.1*cczDistillationNodes depth)
      R.π R.orders hDigits k raw s ∧
    ∀ gates reports, let member := cczStateMembers (a.1*cczDistillationNodes depth) s.verifierState
      R.command split tracks r gates reports hr s = evalProgram ambient gates reports
        (P.roundEval split tracks node member k) (P.roundEval_wires split tracks node member k).le := by
  intro a node k hPosition
  let j : Fin (cczRootJobIndices R.jobs).length := ⟨a.1,(R.address_bounds r hr).1⟩
  let root := R.rootAt j
  have hJobs' := hJobs.symm.trans root.jobsEq
  have hPosition' : before.length = root.before.length := hPosition.trans root.prefixLength.symm
  obtain ⟨hBefore,hAfter⟩ := cczGlobalJobs_split_eq hJobs' hPosition'
  subst before after
  have hSameRoster : root.layout.roster = P.roster := root.rosterEq.trans hRoster.symm
  refine ⟨?_,?_⟩
  · unfold NativeCCZRun.advance
    rw [dif_pos hr]
    exact root.layout.roundAdvance_eq_of_roster P hSameRoster split tracks node _ R.π R.orders root.keyDigits hDigits k raw s
  · intro gates reports member
    unfold NativeCCZRun.command
    change evalProgram ambient gates reports (root.layout.roundEval split tracks node member k) _ = _
    have hEval := root.layout.roundEval_eq_of_place P (root.layout.place_eq_of_roster P hSameRoster) split tracks node member k
    exact cvqcPrivate2_evalProgram_eq_of_circuit_eq ambient gates reports hEval _ _

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodePhysical


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3750000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeEvalProgram
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem cvqcPrivate3_alignedSharedRecord {ambient gates reports : ℕ} (E F : EvalCircuit) (h : E = F)
    (e : E.N ≤ ambient) (f : F.N ≤ ambient) (he : E.circ.flatten.length ≤ gates) (hf : F.circ.flatten.length ≤ gates)
    (x y : Qubits reports) (hxy : x = y) :
    (⟨E,e,he,x⟩ : SharedEvalRecord ambient gates reports) = ⟨F,f,hf,y⟩ := by subst F; subst y; rfl

private theorem cvqcPrivate3_nativeUseLocal_eq_projectNodeUse (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10) (ψ : QState ambient) :
    nativeLocalUseProjected split tracks (member node i) i (raw i) s (P.useBankPlace node member i) ψ =
      P.projectNodeUse node member split tracks raw i s ψ := by
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let F := nativeLocalUseEval split tracks (member node i) i s (P.useBankPlace node member i)
  let hE := P.roundEval_wires split tracks node member (useNodeRound i s)
  have hF : F.N = ambient := rfl
  have he : E = F := P.roundEval_use_eq_local node member split tracks i s
  have hC : (EvalCircuit.restrictWires E hE).1 = (F.circ : Layered ambient) :=
    congrArg Prod.fst (EvalCircuit.restrictWires_congr hE hF he)
  funext x
  let count := (cczUseReadWord s).length*(3*7^v)
  have hReport := EvalCircuit.evalReport_congr hE hF he count x
  change (if ∀ r, nativeRawPacket (evalReport F count x) r = raw i s r then
    runLayered F.circ ψ x else 0) =
    if ∀ r, nativeRawPacket (evalReport E count (hE.symm ▸ x)) r = raw i s r then
      runLayered (EvalCircuit.restrictWires E hE).1 ψ x else 0
  rw [hReport,hC]
  rfl

/-- Exact original-node padded transcript word for all 154 commands.
The two Clifford-only cuts contribute the all-false public reply. -/
def originalNodePaddedReply {reports : ℕ} (useRaw : Fin 14 → UseBankReports v)
    (syndrome : SyndromeRegisters (Report v)) (bell : Fin 11 → BellRecord v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (k : Fin cczDistillationNodeRounds) : Qubits reports :=
  match cczDistillationRoundAt k with
  | .outerEncoder | .outerDecoder => 0
  | .use i s => paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (useRaw i s))
  | .syndrome => paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm syndrome)
  | .decoderH g => paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (bell g))

private def cvqcPrivate3_decoderReadRound (g : Fin 11) : Fin cczDistillationNodeRounds :=
  ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩

private theorem cvqcPrivate3_nodeRoundSchedule :
    List.finRange cczDistillationNodeRounds =
      [⟨0,by decide⟩] ++ (List.finRange 14).flatMap (fun i => (List.finRange 10).map (useNodeRound i)) ++
        [⟨141,by decide⟩,⟨142,by decide⟩] ++ (List.finRange 11).map cvqcPrivate3_decoderReadRound := by decide

private theorem cvqcPrivate3_nodeSyndromePlace_of_members (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (h : a node = b node) : P.syndromePlace node a = P.syndromePlace node b := by
  apply Function.Embedding.ext
  rintro ⟨r,t⟩
  change P.place (node.syndromePacket a r,t) = P.place (node.syndromePacket b r,t)
  change P.place (.inr (node,match syndromeSites.symm r with
    | .inl (s,i) => CCZNodeAuxPacket.useOutput (a node i) i s
    | .inr (.inl (s,c)) => CCZNodeAuxPacket.checkX s c
    | .inr (.inr (s,c)) => CCZNodeAuxPacket.checkZ s c),t) = _
  rw [h]
  rfl

private theorem cvqcPrivate3_nodeDecoderPlace_of_members (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (h : a node = b node) : P.outerDecoderPlace node a = P.outerDecoderPlace node b := by
  apply Function.Embedding.ext
  rintro ⟨r,t⟩
  let s := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm r
  have hr : transversalAddress s.2 s.1 = r := Equiv.apply_symm_apply _ _
  change P.place (node.decoderInputPacket a r,t) = P.place (node.decoderInputPacket b r,t)
  rw [← hr,node.decoderInputPacket_at,node.decoderInputPacket_at]
  exact congrArg (fun place : Fin 78 × Fin (3*7^v) ↪ Fin ambient => place (syndromeDataSite s.1 s.2,t))
    (P.cvqcPrivate3_nodeSyndromePlace_of_members node a b h)

private theorem cvqcPrivate3_nodeBellPlace_of_members (node : CCZTreeNode depth) (a b : CCZPublicMembers depth)
    (h : a node = b node) (g : Fin 11) : P.decoderBellPlace node a g = P.decoderBellPlace node b g := by
  apply Function.Embedding.ext
  rintro ⟨r,t⟩
  change P.place (.inr (node,(cczDecoderBellPacketChoice g r).selected (a node)),t) =
    P.place (.inr (node,(cczDecoderBellPacketChoice g r).selected (b node)),t)
  rw [h]

/-- The entire literal padded 154-command sequence has exactly the
physical amplitudes of the original strict placed-node branch. -/
theorem originalNodeSharedPath {gates reports : ℕ} (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth)
    (actual : Fin cczDistillationNodeRounds → CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (useRaw : Fin 14 → UseBankReports v) (syndrome : SyndromeRegisters (Report v)) (bell : Fin 11 → BellRecord v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hGates : ∀ k, (P.roundEval split tracks node (actual k) k).circ.flatten.length ≤ gates)
    (hInputs : ∀ (i : Fin 14) (s : Fin 10) r,
      node.useInputPacket (actual (useNodeRound i s)) i r = node.useInputPacket fixed i r)
    (hKnown : ∀ (i : Fin 14) (s : Fin 10) g, (cczUseControlCut g).val ≤ s.val →
      actual (useNodeRound i s) node i g = fixed node i g)
    (hStatic : ∀ (k : Fin cczDistillationNodeRounds), 141 ≤ k.val → actual k node = fixed node)
    (ψ : QState ambient) :
    let record (k : Fin cczDistillationNodeRounds) : SharedEvalRecord ambient gates reports :=
      let E := P.roundEval split tracks node (actual k) k
      let hWidth : E.N = ambient := P.roundEval_wires split tracks node (actual k) k
      ⟨E,hWidth.le,hGates k,originalNodePaddedReply useRaw syndrome bell hUse hSyndrome hBell k⟩
    ((List.finRange cczDistillationNodeRounds).map record).foldl sharedEvalCoreStep ψ =
      P.projectPlacedNode node fixed split tracks useRaw syndrome bell ψ := by
  intro record
  let k0 : Fin cczDistillationNodeRounds := ⟨0,by decide⟩
  let kS : Fin cczDistillationNodeRounds := ⟨141,by decide⟩
  let kD : Fin cczDistillationNodeRounds := ⟨142,by decide⟩
  let E0 := nativeOuterEncoderEval (CCZTreeNode.placePackets (cczEncoderPacket node) P.place)
  let ES := nativeSyndromeEval (P.syndromePlace node fixed)
  let ED := nativeOuterDecoderEval (P.outerDecoderPlace node fixed)
  have h0 : P.roundEval split tracks node (actual k0) k0 = E0 := rfl
  have hs : P.roundEval split tracks node (actual kS) kS = ES := by
    change nativeSyndromeEval (P.syndromePlace node (actual kS)) = _
    rw [P.cvqcPrivate3_nodeSyndromePlace_of_members node (actual kS) fixed (hStatic kS (by decide))]
  have hd : P.roundEval split tracks node (actual kD) kD = ED := by
    change nativeOuterDecoderEval (P.outerDecoderPlace node (actual kD)) = _
    rw [P.cvqcPrivate3_nodeDecoderPlace_of_members node (actual kD) fixed (hStatic kD (by decide))]
  have hb (g : Fin 11) : P.roundEval split tracks node (actual (cvqcPrivate3_decoderReadRound g)) (cvqcPrivate3_decoderReadRound g) =
      nativeBellReadEval (pairs := 1) (P.decoderBellPlace node fixed g) := by
    have hRound : cczDistillationRoundAt (cvqcPrivate3_decoderReadRound g) = .decoderH g := cczDistillationRoundAt_hadamard g
    rw [roundEval,hRound]
    change nativeBellReadEval (pairs := 1) (P.decoderBellPlace node (actual (cvqcPrivate3_decoderReadRound g)) g) = _
    rw [P.cvqcPrivate3_nodeBellPlace_of_members node (actual (cvqcPrivate3_decoderReadRound g)) fixed (hStatic (cvqcPrivate3_decoderReadRound g) (by
      change 141 ≤ 143+g.val
      omega))]
  have hRec0 (χ : QState ambient) : sharedEvalCoreStep χ (record k0) = @runLayered ambient E0.circ χ := by
    have fit : E0.circ.flatten.length ≤ gates := h0 ▸ hGates k0
    have hEq : record k0 = ⟨E0,le_rfl,fit,0⟩ := cvqcPrivate3_alignedSharedRecord _ _ h0 _ _ _ _ _ _ rfl
    rw [hEq]
    funext x
    have hr : evalReport E0 reports x = 0 := rfl
    exact (sharedEvalCoreStep_fullWidth E0 fit (0 : Qubits reports) χ x).trans (if_pos hr)
  have hRecD (χ : QState ambient) : sharedEvalCoreStep χ (record kD) = @runLayered ambient ED.circ χ := by
    have fit : ED.circ.flatten.length ≤ gates := hd ▸ hGates kD
    have hEq : record kD = ⟨ED,le_rfl,fit,0⟩ := cvqcPrivate3_alignedSharedRecord _ _ hd _ _ _ _ _ _ rfl
    rw [hEq]
    funext x
    have hr : evalReport ED reports x = 0 := rfl
    exact (sharedEvalCoreStep_fullWidth ED fit (0 : Qubits reports) χ x).trans (if_pos hr)
  have hRecS (χ : QState ambient) : sharedEvalCoreStep χ (record kS) = P.syndromeDecoderBranch node fixed syndrome χ := by
    have fit : ES.circ.flatten.length ≤ gates := hs ▸ hGates kS
    have hEq : record kS = ⟨ES,le_rfl,fit,paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm syndrome)⟩ :=
      cvqcPrivate3_alignedSharedRecord _ _ hs _ _ _ _ _ _ rfl
    rw [hEq]
    exact P.syndromeSharedReadout node fixed syndrome hSyndrome χ fit
  have hRecB (g : Fin 11) (χ : QState ambient) :
      sharedEvalCoreStep χ (record (cvqcPrivate3_decoderReadRound g)) = P.decoderCommandBranch node fixed split tracks bell g χ := by
    let E := nativeBellReadEval (pairs := 1) (P.decoderBellPlace node fixed g)
    have he : P.roundEval split tracks node (actual (cvqcPrivate3_decoderReadRound g)) (cvqcPrivate3_decoderReadRound g) = E := hb g
    have fit : E.circ.flatten.length ≤ gates := Eq.mp (congrArg (fun e : EvalCircuit => e.circ.flatten.length ≤ gates) he)
      (hGates (cvqcPrivate3_decoderReadRound g))
    have hRep : originalNodePaddedReply useRaw syndrome bell hUse hSyndrome hBell (cvqcPrivate3_decoderReadRound g) =
        paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (bell g)) := by
      unfold originalNodePaddedReply
      rw [show cczDistillationRoundAt (cvqcPrivate3_decoderReadRound g) = .decoderH g from cczDistillationRoundAt_hadamard g]
    have hEq : record (cvqcPrivate3_decoderReadRound g) = ⟨E,le_rfl,fit,_⟩ :=
      cvqcPrivate3_alignedSharedRecord _ _ (hb g) _ _ _ _ _ _ hRep
    rw [hEq,P.decoderCommandBranch_eq]
    exact P.decoderHSharedReadout node fixed bell g hBell χ fit
  have hRecUse (i : Fin 14) (s : Fin 10) (χ : QState ambient) :
      sharedEvalCoreStep χ (record (useNodeRound i s)) = P.projectNodeUse node fixed split tracks useRaw i s χ := by
    have he : originalNodePaddedReply useRaw syndrome bell hUse hSyndrome hBell (useNodeRound i s) =
        paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (useRaw i s)) := by
      unfold originalNodePaddedReply
      rw [show cczDistillationRoundAt (useNodeRound i s) = .use i s from cczDistillationRoundAt_use i s]
    let k := useNodeRound i s
    let E := P.roundEval split tracks node (actual k) k
    have hWidth : E.N = ambient := P.roundEval_wires split tracks node (actual k) k
    have hEq : record k =
      ⟨E,hWidth.le,hGates k,paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (useRaw i s))⟩ :=
      cvqcPrivate3_alignedSharedRecord E E rfl hWidth.le hWidth.le (hGates k) (hGates k) _ _ he
    change sharedEvalCoreStep χ (record k) = _
    rw [hEq]
    exact (P.useRoundSharedReadout node (actual (useNodeRound i s)) fixed split tracks i s (hInputs i s) (hKnown i s)
      (useRaw i) (hUse s) χ (hGates (useNodeRound i s))).trans (P.cvqcPrivate3_nativeUseLocal_eq_projectNodeUse node fixed split tracks useRaw i s χ)
  have listToFin {m : ℕ} (A : Fin m → SharedEvalRecord ambient gates reports)
      (f : Fin m → QState ambient → QState ambient)
      (he : ∀ i χ, sharedEvalCoreStep χ (A i) = f i χ) (χ : QState ambient) (j : Fin (m+1)) :
      (((List.finRange m).map A).take j.val).foldl sharedEvalCoreStep χ =
        Fin.induction χ f j := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have hj : j.val < ((List.finRange m).map A).length := by simp only [List.length_map,List.length_finRange]; exact j.isLt
      have ha : ((List.finRange m).map A)[j.val] = A j := by
        rw [List.getElem_map,List.getElem_finRange]
        rfl
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ,List.take_succ_eq_append_getElem hj,List.foldl_append,ih,ha,List.foldl_cons,List.foldl_nil,
        Fin.induction_succ,he]
  have hUseFold (χ : QState ambient) :
      (((List.finRange 14).flatMap (fun i => (List.finRange 10).map (useNodeRound i))).map record).foldl sharedEvalCoreStep χ =
        P.projectNodeUseLayer node fixed split tracks useRaw χ := by
    rw [List.map_flatMap,List.foldl_flatMap]
    unfold projectNodeUseLayer
    congr 1
    funext y i
    have h := listToFin (fun s => record (useNodeRound i s)) (P.projectNodeUse node fixed split tracks useRaw i) (hRecUse i) y 10
    rw [List.take_of_length_le (by simp only [List.length_map,List.length_finRange]; decide)] at h
    exact h
  have hBFold (χ : QState ambient) :
      (((List.finRange 11).map cvqcPrivate3_decoderReadRound).map record).foldl sharedEvalCoreStep χ =
        P.decoderCommandPrefix node fixed split tracks bell χ 11 := by
    have h := listToFin (fun g => record (cvqcPrivate3_decoderReadRound g)) (P.decoderCommandBranch node fixed split tracks bell) hRecB χ 11
    rw [List.take_of_length_le (by simp only [List.length_map,List.length_finRange]; decide)] at h
    exact h
  rw [cvqcPrivate3_nodeRoundSchedule]
  simp only [List.map_append,List.foldl_append,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
  change (((List.finRange 11).map cvqcPrivate3_decoderReadRound).map record).foldl sharedEvalCoreStep
    (sharedEvalCoreStep (sharedEvalCoreStep
      ((((List.finRange 14).flatMap (fun i => (List.finRange 10).map (useNodeRound i))).map record).foldl
          sharedEvalCoreStep (sharedEvalCoreStep ψ (record k0))) (record kS)) (record kD)) = _
  simp only [hRec0,hUseFold,hRecS,hRecD,hBFold]
  rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralReplyTable


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval

/-- Group the literal replies by consecutive nodes of the original
controller clock. -/
def literalNodeReplyTable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (Word : Type*) :
    (Fin R.horizon → Word) ≃ (Fin R.nodes → Fin cczDistillationNodeRounds → Word) :=
  let e : Fin R.nodes × Fin cczDistillationNodeRounds ≃ Fin R.horizon := finProdFinEquiv
  (Equiv.arrowCongr e.symm (Equiv.refl Word)).trans (Equiv.curry _ _ Word)

@[simp] theorem literalNodeReplyTable_apply {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (raw : Fin R.horizon → Word) (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
    R.literalNodeReplyTable Word raw i k = raw (finProdFinEquiv (i,k)) := rfl

/-- Reindex the original chronological replies by their root, bottom-up
node ordinal and local operation. It preserves each literal report. -/
def literalReplyTable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (Word : Type*) :
    (Fin R.horizon → Word) ≃
      (Fin (cczRootJobIndices R.jobs).length → Fin (cczDistillationNodes depth) → Fin cczDistillationNodeRounds → Word) :=
  let Roots := Fin (cczRootJobIndices R.jobs).length
  let Nodes := Fin (cczDistillationNodes depth)
  let Local := Fin cczDistillationNodeRounds
  let e : Roots × (Nodes × Local) ≃ Fin R.horizon :=
    (Equiv.prodAssoc Roots Nodes Local).symm.trans ((finProdFinEquiv.prodCongr (Equiv.refl Local)).trans finProdFinEquiv)
  (Equiv.arrowCongr e.symm (Equiv.refl Word)).trans ((Equiv.curry Roots (Nodes × Local) Word).trans
    (Equiv.piCongrRight fun _ => Equiv.curry Nodes Local Word))

theorem literalReplyTable_apply {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (raw : Fin R.horizon → Word) (j : Fin (cczRootJobIndices R.jobs).length) (i : Fin (cczDistillationNodes depth))
    (k : Fin cczDistillationNodeRounds) :
    ∃ fit : (j.val*cczDistillationNodes depth+i.val)*cczDistillationNodeRounds+k.val < R.horizon,
      R.literalReplyTable Word raw j i k = raw ⟨(j.val*cczDistillationNodes depth+i.val)*cczDistillationNodeRounds+k.val,fit⟩ := by
  let r : Fin R.horizon := finProdFinEquiv (finProdFinEquiv (j,i),k)
  have hVal : r.val = (j.val*cczDistillationNodes depth+i.val)*cczDistillationNodeRounds+k.val := by
    change k.val+cczDistillationNodeRounds*(i.val+cczDistillationNodes depth*j.val) = _
    ac_rfl
  refine ⟨hVal ▸ r.isLt,?_⟩
  change raw r = _
  exact congrArg raw (Fin.ext hVal)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalRawRender


set_option autoImplicit false
set_option maxRecDepth 9700
set_option maxHeartbeats 2700000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection

/-- Original public clock for the final eleven native decoder H reads. -/
def originalDecoderReadRound (g : Fin 11) : Fin cczDistillationNodeRounds :=
  ⟨143+g.val,by have := g.isLt; change 143+g.val < 154; omega⟩

theorem originalNodePaddedReply_use {v reports : ℕ} (raw : OriginalNodeRecords v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) (i : Fin 14) (s : Fin 10) :
    originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell (useNodeRound i s) =
      paddedOutcome (hUse s) ((nativeRawPacketEquiv v _).symm (raw.1 i s)) := by
  unfold originalNodePaddedReply
  rw [show cczDistillationRoundAt (useNodeRound i s) = .use i s from cczDistillationRoundAt_use i s]

theorem originalNodePaddedReply_syndrome {v reports : ℕ} (raw : OriginalNodeRecords v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell ⟨141,by decide⟩ =
      paddedOutcome hSyndrome ((nativeSyndromeRawEquiv v).symm raw.2.1) := rfl

theorem originalNodePaddedReply_decoderH {v reports : ℕ} (raw : OriginalNodeRecords v)
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) (g : Fin 11) :
    originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell (originalDecoderReadRound g) =
      paddedOutcome hBell ((nativeSingleBellRawEquiv v).symm (raw.2.2 g)) := by
  unfold originalNodePaddedReply
  rw [show cczDistillationRoundAt (originalDecoderReadRound g) = .decoderH g from cczDistillationRoundAt_hadamard g]

/-- Every complete original raw node record is recoverable from its
154 canonically padded public replies. -/
theorem originalNodePaddedReply_injective {v reports : ℕ}
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    Function.Injective (fun raw : OriginalNodeRecords v => originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell) := by
  intro a b h
  refine Prod.ext (funext fun i => funext fun s => ?_) (Prod.ext ?_ (funext fun g => ?_))
  · have he := congrFun h (useNodeRound i s)
    dsimp only at he
    rw [originalNodePaddedReply_use a hUse hSyndrome hBell i s,originalNodePaddedReply_use b hUse hSyndrome hBell i s] at he
    exact (nativeRawPacketEquiv v _).symm.injective ((paddedOutcome (hUse s)).injective he)
  · have he := congrFun h ⟨141,by decide⟩
    dsimp only at he
    rw [originalNodePaddedReply_syndrome a hUse hSyndrome hBell,originalNodePaddedReply_syndrome b hUse hSyndrome hBell] at he
    exact (nativeSyndromeRawEquiv v).symm.injective ((paddedOutcome hSyndrome).injective he)
  · have he := congrFun h (originalDecoderReadRound g)
    dsimp only at he
    rw [originalNodePaddedReply_decoderH a hUse hSyndrome hBell g,originalNodePaddedReply_decoderH b hUse hSyndrome hBell g] at he
    exact (nativeSingleBellRawEquiv v).symm.injective ((paddedOutcome hBell).injective he)

/-- The chronological verifier sees these exact serialized public words. -/
def originalNodePaddedReplyList {v reports : ℕ}
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) (raw : OriginalNodeRecords v) : List Str :=
  List.ofFn (fun k => List.ofFn (originalNodePaddedReply raw.1 raw.2.1 raw.2.2 hUse hSyndrome hBell k))

theorem originalNodePaddedReplyList_injective {v reports : ℕ}
    (hUse : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hSyndrome : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    Function.Injective (originalNodePaddedReplyList hUse hSyndrome hBell) := by
  intro a b h
  apply originalNodePaddedReply_injective hUse hSyndrome hBell
  funext k j
  have hr := congrArg (fun l : List Str => l[k.val]?) h
  change (List.ofFn fun k => List.ofFn (originalNodePaddedReply a.1 a.2.1 a.2.2 hUse hSyndrome hBell k))[k.val]? =
    (List.ofFn fun k => List.ofFn (originalNodePaddedReply b.1 b.2.1 b.2.2 hUse hSyndrome hBell k))[k.val]? at hr
  simp only [List.getElem?_ofFn,dif_pos k.isLt,Option.some.injEq] at hr
  have hp := congrArg (fun l : Str => l[j.val]?) hr
  simpa only [List.getElem?_ofFn,dif_pos j.isLt,Option.some.injEq] using hp

/-- The leading bits of a padded report are exactly the original
physical report consumed by its strict decoder. -/
theorem originalPaddedReply_prefix {reports count : ℕ} (hCount : count ≤ reports) (raw : Qubits count) :
    (fun j : Fin count => (List.ofFn (paddedOutcome hCount raw)).getD j.val false) = raw := by
  funext j
  have h : j.val < (List.ofFn (paddedOutcome hCount raw)).length := by
    simpa only [List.length_ofFn] using j.isLt.trans_le hCount
  rw [List.getD_eq_getElem _ _ h,List.getElem_ofFn]
  change (if h : j.val < count then raw ⟨j.val,h⟩ else false) = raw j
  exact dif_pos j.isLt

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralDecoderReverse


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}

/-- Every accepted literal eleven-Bell decoder supplies a full strict
mathematical decoder history on exactly the original clipped records
and physical keys. Its final keys occupy the actual surviving slots. -/
theorem literalDecoderReplayPrefix_recoverFrame (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) (raw : Fin 11 → Str) (s t : NativeCCZKeyState v)
    (hLen : s.pads.length = ambient) (fresh : DecoderPairKeys v) (keys : RegisterKeys v 42)
    (hInitial : ∀ j, P.liveTreePad hDigits s
      (node.decoderWorkingPackets (cczStateMembers first s.verifierState) 0 j) = keys j)
    (hFresh : ∀ (g : Fin 11) (r : Fin 2), P.liveTreePad hDigits s (.inr (node,CCZNodeAuxPacket.decoderH g r)) =
      if r = 0 then (fresh g).1 else (fresh g).2)
    (hAccept : P.literalDecoderReplayPrefix split tracks node first π orders hDigits raw s 11 = some t) :
    let record (g : Fin 11) := nativeSingleBellRawEquiv v (fun j => (raw g).getD j.val false)
    (∀ g : Fin 11, 2*(3*7^v) ≤ (raw g).length) ∧
    ∃ z, decoderFramePrefix π fresh record keys 11 = some z ∧ t.controls = s.controls ∧
      (∀ j, P.liveTreePad hDigits t
        (node.decoderWorkingPackets (cczStateMembers first t.verifierState) 11 j) = z.1 j) ∧
      ∀ a, (∀ g : Fin 11, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) →
        P.liveTreePad hDigits t a = P.liveTreePad hDigits s a := by
  intro record
  obtain ⟨state,hZero,hLast,hSteps,_⟩ :=
    P.literalDecoderReplayPrefix_path split tracks node first π orders hDigits raw s t hAccept
  let replay := P.literalDecoderReplayPrefix split tracks node first π orders hDigits raw s
  have hAt (j : Fin 12) : replay j = some (state j) := by
    induction j using Fin.induction with
    | zero => exact congrArg some hZero.symm
    | succ g ih =>
      unfold replay literalDecoderReplayPrefix
      rw [Fin.induction_succ]
      change (replay g.castSucc).bind _ = _
      rw [ih,Option.bind_some]
      exact hSteps g
  have hStrict (g : Fin 11) := (P.roundAdvance_decoderH_literal split tracks node first π orders hDigits
    g (raw g) (state g.castSucc) (state g.succ)).1 (hSteps g)
  have hWidth (g : Fin 11) : 2*(3*7^v) ≤ (raw g).length := (hStrict g).1
  have hReport (g : Fin 11) : nativeBellRawPair (pairs := 1) (fun j => (raw g).getD j.val false) 0 = record g := rfl
  have hAnalytic (j : Fin 12) : ∃ z, decoderFramePrefix π fresh record keys j = some z := by
    induction j using Fin.induction with
    | zero => exact ⟨(keys,1),rfl⟩
    | succ g ih =>
      obtain ⟨prev,hPrev⟩ := ih
      obtain ⟨mid,hMid,_,_,hWork,hOutside⟩ :=
        P.literalDecoderReplayPrefix_honest split tracks node first π orders hDigits raw s hLen hWidth
          fresh record hReport keys hInitial hFresh g.castSucc prev hPrev
      have hm : mid = state g.castSucc := Option.some.inj (hMid.symm.trans (hAt g.castSucc))
      subst mid
      let m : CCZPublicMembers depth := cczStateMembers first (state g.castSucc).verifierState
      let chart := P.typedPacketContext (cczDecoderHKeyPacket node m g) (cczDecoderHRecipient node g) hDigits
      have hRead0 : chart.readKeys (state g.castSucc) 0 = prev.1 (decoderHData g) := by
        rw [typedPacketContext_readKeys_at,cczDecoderHKeyPacket_zero]
        exact hWork (decoderHData g)
      have hRead1 : chart.readKeys (state g.castSucc) 1 = (fresh g).1 := by
        rw [typedPacketContext_readKeys_at,cczDecoderHKeyPacket_first,hOutside,hFresh,if_pos rfl]
        intro j hj he
        have hAddr : CCZNodeAuxPacket.decoderH g 0 = CCZNodeAuxPacket.decoderH j 1 :=
          congrArg Prod.snd (Sum.inr.inj he)
        have hPair := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hAddr)))
        exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hPair)
      obtain ⟨b,hBell,_⟩ := (hStrict g).2
      change decodeBell v π (chart.readKeys (state g.castSucc) 0) (chart.readKeys (state g.castSucc) 1) (record g) = some b at hBell
      rw [hRead0,hRead1] at hBell
      unfold decoderFramePrefix
      rw [Fin.induction_succ]
      change ∃ z, (decoderFramePrefix π fresh record keys g.castSucc).bind (decoderFrameStep π fresh record g) = some z
      rw [hPrev,Option.bind_some]
      unfold decoderFrameStep
      simp only [hBell]
      exact ⟨_,rfl⟩
  obtain ⟨z,hFrame⟩ := hAnalytic 11
  obtain ⟨last,hReplay,hControls,_,hWorking,hOutside⟩ :=
    P.literalDecoderReplayPrefix_honest split tracks node first π orders hDigits raw s hLen hWidth fresh record
      hReport keys hInitial hFresh 11 z hFrame
  have hEq : last = t := Option.some.inj (hReplay.symm.trans hAccept)
  exact ⟨hWidth,z,hFrame,hEq ▸ hControls,hEq ▸ hWorking,fun a ha =>
    hEq ▸ hOutside a (fun g _ => ha g)⟩

/-- On any accepted original node suffix, the literal syndrome reply
and eleven decoder replies determine their exact strict mathematical
records and retained root keys. The middle Clifford accepts every raw
reply while applying its original pad-frame update. -/
theorem literalSyndromeTail_recoverFrame (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (hDigits : ∀ k ∈ P.keys, k.length ≤ 2) (rawSyndrome rawClifford : Str) (rawH : Fin 11 → Str)
    (s t : NativeCCZKeyState v) (hLen : s.pads.length = ambient) (keys : RegisterKeys v 78)
    (hRead : ∀ j, P.liveTreePad hDigits s (node.syndromePacket (cczStateMembers first s.verifierState) j) = keys j)
    (fresh : DecoderPairKeys v)
    (hFresh : ∀ (g : Fin 11) (r : Fin 2), P.liveTreePad hDigits s (.inr (node,CCZNodeAuxPacket.decoderH g r)) =
      if r = 0 then (fresh g).1 else (fresh g).2)
    (hAccept : ((P.roundAdvance split tracks node first π orders hDigits ⟨141,by decide⟩ rawSyndrome s).bind
        (P.roundAdvance split tracks node first π orders hDigits ⟨142,by decide⟩ rawClifford)).bind
        (fun q => P.literalDecoderReplayPrefix split tracks node first π orders hDigits rawH q 11) = some t) :
    let syndrome := nativeSyndromeRawEquiv v (fun j => rawSyndrome.getD j.val false)
    let record (g : Fin 11) := nativeSingleBellRawEquiv v (fun j => (rawH g).getD j.val false)
    36*(3*7^v) ≤ rawSyndrome.length ∧ zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys keys)) syndrome ∧
      (∀ g : Fin 11, 2*(3*7^v) ≤ (rawH g).length) ∧
      ∃ z, decoderFramePrefix π fresh record
        (runThreeBlockCnotKeys outerDecoderGates (syndromeDataKeys (runSyndromeKeys keys))) 11 = some z ∧
        t.controls = s.controls ∧
        (∀ j, P.liveTreePad hDigits t
          (node.decoderWorkingPackets (cczStateMembers first t.verifierState) 11 j) = z.1 j) ∧
        ∀ a, (∀ j, node.decoderInputPacket (cczStateMembers first s.verifierState) j ≠ a) →
          (∀ g, a ≠ .inr (node,CCZNodeAuxPacket.decoderH g 1)) →
          P.liveTreePad hDigits t a = P.liveTreePad hDigits s a := by
  intro syndrome record
  obtain ⟨ready,hReady,hDecoder⟩ := Option.bind_eq_some_iff.mp hAccept
  obtain ⟨mid,hMid,hClifford⟩ := Option.bind_eq_some_iff.mp hReady
  let m : CCZPublicMembers depth := cczStateMembers first s.verifierState
  let chart := P.typedPacketContext (node.syndromePacket m) (node.decoderInputPacket m) hDigits
  have hKeys : chart.readKeys s = keys := funext hRead
  obtain ⟨hWidth,hSyndrome,_⟩ :=
    (P.roundAdvance_syndrome_literal split tracks node first π orders hDigits rawSyndrome s mid).1 hMid
  change zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys (chart.readKeys s))) syndrome at hSyndrome
  rw [hKeys] at hSyndrome
  obtain ⟨mid',hMid',hMidControl,hMidLen,hMidKeys,hMidAway⟩ :=
    P.roundAdvance_syndrome_honest split tracks node first π orders hDigits rawSyndrome s hLen keys syndrome
      hWidth rfl hSyndrome hRead
  have hm : mid' = mid := Option.some.inj (hMid'.symm.trans hMid)
  subst mid'
  obtain ⟨ready',hReady',hReadyControl,hReadyLen,hReadyKeys,hReadyAway⟩ :=
    P.roundAdvance_outerDecoder_honest split tracks node first π orders hDigits rawClifford mid hMidLen
      (syndromeDataKeys (runSyndromeKeys keys)) hMidKeys
  have hr : ready' = ready := Option.some.inj (hReady'.symm.trans hClifford)
  subst ready'
  have hFresh' (g : Fin 11) (r : Fin 2) : P.liveTreePad hDigits ready (.inr (node,CCZNodeAuxPacket.decoderH g r)) =
      if r = 0 then (fresh g).1 else (fresh g).2 := by
    rw [hReadyAway _ (fun j => decoderInput_ne_fresh node _ j g r),
      hMidAway _ (fun j => decoderInput_ne_fresh node _ j g r),hFresh]
  obtain ⟨hWidths,z,hFrame,hControl,hFinal,hDecoderAway⟩ := P.literalDecoderReplayPrefix_recoverFrame split tracks node first π orders
    hDigits rawH ready t hReadyLen fresh _ hReadyKeys hFresh' hDecoder
  refine ⟨hWidth,hSyndrome,hWidths,z,hFrame,hControl.trans (hReadyControl.trans hMidControl),hFinal,?_⟩
  intro a hOutside hH
  have hMembers : cczStateMembers (depth := depth) first mid.verifierState = cczStateMembers first s.verifierState := by
    unfold cczStateMembers NativeCCZVerifierState.member
    rw [show mid.verifierState.controls = s.verifierState.controls from hMidControl]
  rw [hDecoderAway a hH,hReadyAway a,hMidAway a hOutside]
  rw [hMembers]
  exact hOutside

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZChronologicalReportMass


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open NativeFixedTranscript
open scoped Classical

/-- Concatenate the padded raw reports of all original bottom-up nodes
in the chronological ledger. Every node's raw reply is counted once. -/
def literalRenderNodeReports {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word)) :
    (Fin R.nodes → OriginalNodeRecords v) ↪ (Fin R.horizon → Word) :=
  (Function.Embedding.piCongrRight (fun _ => pad)).trans (R.literalNodeReplyTable Word).symm.toEmbedding

@[simp] theorem literalRenderNodeReports_at {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word))
    (raw : Fin R.nodes → OriginalNodeRecords v) (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
    R.literalRenderNodeReports pad raw (finProdFinEquiv (i,k)) = pad (raw i) k := by
  have h := congrFun (congrFun ((R.literalNodeReplyTable Word).apply_symm_apply (fun i => pad (raw i))) i) k
  change (R.literalNodeReplyTable Word).symm (fun i => pad (raw i)) (finProdFinEquiv (i,k)) = _
  simpa only [literalNodeReplyTable_apply] using h

/-- Summing the physical Born mass of each strict node once gives the
full mass of the original padded chronological report family. Rejection
can discard a raw reply at any node and that branch contributes zero. -/
theorem literalChronologicalReportMass {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    {Word σ : Type} [Fintype Word] [Fintype (OriginalNodeRecords v)]
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word)) (weight : σ → ℝ)
    (advance : Fin R.nodes → OriginalNodeRecords v → σ → Option σ)
    (invariant : Fin (R.nodes+1) → σ → Prop) (initial : σ) (hInitial : invariant 0 initial)
    (hNode : ∀ i s, invariant i.castSucc s →
      (∑ raw, (advance i raw s).elim 0 weight) = weight s ∧
        ∀ raw t, advance i raw s = some t → invariant i.succ t) :
    let render := R.literalRenderNodeReports pad
    let finish (raw : Fin R.nodes → OriginalNodeRecords v) :=
      (List.ofFn fun i => advance i (raw i)).foldl (fun s f => s.bind f) (some initial)
    (∑ q : Fin R.horizon → Word, if h : ∃ raw, render raw = q ∧ ∃ s, finish raw = some s then
      weight h.choose_spec.2.choose else 0) = weight initial := by
  classical
  intro render finish
  let _ : Fintype (Fin R.nodes → OriginalNodeRecords v) := Pi.instFintype
  let valid (raw : Fin R.nodes → OriginalNodeRecords v) (s : σ) := finish raw = some s
  have hPadded := nativePaddedUse_sum valid render (fun _ s => weight s)
  refine Eq.trans ?_ (Eq.trans hPadded ?_)
  · apply Finset.sum_congr rfl
    intro q _
    by_cases h : ∃ raw, render raw = q ∧ ∃ s, finish raw = some s
    · rw [dif_pos h,dif_pos (show ∃ raw, render raw = q ∧ ∃ s, valid raw s from h)]
    · rw [dif_neg h,dif_neg (show ¬ ∃ raw, render raw = q ∧ ∃ s, valid raw s from h)]
  let w (s : Option σ) := s.elim 0 weight
  let I (i : Fin (R.nodes+1)) (s : Option σ) := ∀ q, s = some q → invariant i q
  have hStep (i : Fin R.nodes) (s : Option σ) (hInvariant : I i.castSucc s) :
      (∑ raw, w (s.bind (advance i raw))) = w s ∧ ∀ raw, I i.succ (s.bind (advance i raw)) := by
    cases s with
    | none => exact ⟨by simp [w],fun r t h => by contradiction⟩
    | some q => exact hNode i q (hInvariant q rfl)
  have hFold := chronologicalFold_mass w R.nodes (fun _ => OriginalNodeRecords v)
    (fun i r s => s.bind (advance i r)) I (some initial) (fun q h => (Option.some.inj h) ▸ hInitial) hStep
  have hFold' : (∑ raw, w (finish raw)) = weight initial := by
    convert hFold using 1
    apply Finset.sum_congr (by ext raw; simp)
    intro raw _
    apply congrArg w
    have hMap : (List.ofFn fun i (s : Option σ) => s.bind (advance i (raw i))) =
        (List.ofFn fun i => advance i (raw i)).map (fun f (s : Option σ) => s.bind f) := by
      rw [List.map_ofFn]
      rfl
    rw [hMap,List.foldl_map]
    rfl
  refine (Finset.sum_congr rfl fun raw _ => ?_).trans hFold'
  cases hFinish : finish raw with
  | none => simp [w,valid,hFinish]
  | some s =>
    let hExists : ∃ t, valid raw t := ⟨s,hFinish⟩
    rw [dif_pos hExists]
    have hs : hExists.choose = s := Option.some.inj (hExists.choose_spec.symm.trans hFinish)
    rw [hs]
    rfl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZDisclosureController


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeRoundSerializer TriorthogonalCCZ TrapCode

attribute [local irreducible] protocolScale

/-- One controller runs all original Section 10 branches extending the
certified Four history. Its order table, retained bank, commands and
acceptance are read from the same original verifier and private tape. -/
theorem protocolOriginalCCZController_afterFour_of_accepted {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past tr : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cut := front.rounds x
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let done := prior.rounds x
    done = begin+count →
    (∀ q : Transcript, q.length < done → V.next (V.view x tape q) = prior.next (prior.view x tape q)) →
    past.length = cut+1 → (front.output (front.view x tape (past.take cut))).isSome = true →
    past <+: tr → tr.length = begin → (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome = true →
    ∃ R : NativeCCZRun v depth (Pprep lam C).n,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = count ∧
      R.orders = protocolDistillationOrderTable lam C (offset x).length tape ∧
      ∀ q : Transcript, tr <+: q →
        let view := V.view x tape q
        let current := R.stateAt split tracks begin (V.msgBound x) q
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape q) = current.map (fun _ => []) ∧
        ∀ h : q.length-begin < R.horizon, V.next view = (current.map (R.command split tracks (q.length-begin)
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] := by
  intro x μ v depth cut begin count done hDone hNext hPast hPass hPrefix hBegin hPassFour
  have hCut : cut ≤ past.length := by rw [hPast]; exact Nat.le_succ _
  have hCutLen : (past.take cut).length = cut := by rw [List.length_take,Nat.min_eq_left hCut]
  obtain ⟨R,hJobs,hHorizon,hOrder,hAt⟩ := hCCZ.2.1 lam C tape (past.take cut) hCutLen hPass
  have hOrderExact : R.orders = protocolDistillationOrderTable lam C (offset x).length tape := by
    rw [← hFront.preparationOffset_eq_coinLen_sub lam C]
    exact hOrder
  refine ⟨R,hJobs,hHorizon,hOrderExact,?_⟩
  intro q hq view current
  have hTake : q.take cut = past.take cut := by
    obtain ⟨tail,rfl⟩ := hPrefix.trans hq
    exact List.take_append_of_le_length hCut
  have hBefore : q.take begin = tr := by
    obtain ⟨tail,rfl⟩ := hq
    rw [← hBegin,List.take_append_length]
  obtain ⟨hBank,hState,hVerdict,hSend⟩ := hAt q hTake
  have hPriorView : prior.view x tape q = view := by
    change prior.view x tape q = V.view x tape q
    unfold ClassicalVerifier.view
    rw [hCap]
  have hStateCap : R.stateAt split tracks begin (prior.msgBound x) q = current := by
    change R.stateAt split tracks begin (prior.msgBound x) q = R.stateAt split tracks begin (V.msgBound x) q
    rw [hCap]
  rw [hPriorView] at hBank hState
  rw [hStateCap] at hState hVerdict hSend
  rw [hBefore,hPassFour] at hVerdict hSend
  refine ⟨hBank,hState,hVerdict,?_⟩
  intro hRelative
  have hBeginLe : begin ≤ q.length := hBegin.symm.le.trans hq.length_le
  have hShort : q.length < done := by rw [hDone]; omega
  exact (hNext q hShort).trans (hSend hBeginLe hRelative)

/-- The original empty acceptance word is sufficient to enter the
same Section 10 controller and keep all its actual callbacks. -/
theorem protocolOriginalCCZController_afterFour {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past tr : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let cut := front.rounds x
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let done := prior.rounds x
    done = begin+count →
    (∀ q : Transcript, q.length < done → V.next (V.view x tape q) = prior.next (prior.view x tape q)) →
    past.length = cut+1 → (front.output (front.view x tape (past.take cut))).isSome = true →
    past <+: tr → tr.length = begin → beforeCCZ.output (beforeCCZ.view x tape tr) = some [] →
    ∃ R : NativeCCZRun v depth (Pprep lam C).n,
      R.jobs = protocolPreparationJobs lam C ∧ R.horizon = count ∧
      R.orders = protocolDistillationOrderTable lam C (offset x).length tape ∧
      ∀ q : Transcript, tr <+: q →
        let view := V.view x tape q
        let current := R.stateAt split tracks begin (V.msgBound x) q
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape q) = current.map (fun _ => []) ∧
        ∀ h : q.length-begin < R.horizon, V.next view = (current.map (R.command split tracks (q.length-begin)
          (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD [] := by
  intro x μ v depth cut begin count done hDone hNext hPast hPass hPrefix hBegin hFour
  have hAdmit : (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome = true := by
    rw [hFour]
    rfl
  exact protocolOriginalCCZController_afterFour_of_accepted hFront hCCZ hCap lam C tape past tr
    hDone hNext hPast hPass hPrefix hBegin hAdmit

end QSampVerif.HNTest.NativeMeasurement

end


