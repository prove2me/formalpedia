-- Prove2me | Definitions.hex_ff.hex_02.Def_CVQC_TargetCircuit_829aa77e30
-- name    : CVQC_TargetCircuit_829aa77e30
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:15:57.712333+00:00
-- url     : https://prove2.me/theorems/ff023ce4-7b36-5a03-a324-3d084b5b40c2
-- title:
--   Target Original CCZ Forest Ledger
-- statement:
--   - **Target Original CCZ Forest Ledger.** A complete strict original CCZ word produces the joint target input and its Born weight on the same root-major placed node fold.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetOriginalCCZForestLedger](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalCCZForestLedger.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalCCZForestLedger.lean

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

import Definitions.hex_cb.hex_20.Def_CVQC_TargetCircuit_f2563ab7f8
import Definitions.hex_bd.hex_27.Def_CVQC_CCZ_325adc7b0a



set_option autoImplicit false
set_option maxRecDepth 3800
set_option maxHeartbeats 420000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open TriorthogonalCCZ TriorthogonalCCZ.CCZGlobalPreparationLayout HNTest.NativeMeasurement NativeEvalProgram RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolScale

noncomputable section

private theorem originalStrictTree_eliminateChartEquality {v depth : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    {π π' : Equiv.Perm (Positions v)} (hπ : π = π')
    (aux : CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
    {order order' : CCZTreeNode depth → Fin 14 → Fin 3 → Bool} (hOrder : order = order')
    (leaf : Fin (14^depth) → RegisterKeys v 3) (raw : CCZTreeNode depth → OriginalNodeRecords v)
    (member : CCZPublicMembers depth)
    (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π)
    (hValid : OriginalTreeStrict split tracks π aux order leaf raw)
    (hMatch : ∀ n, OriginalNodeReplayMatches split tracks π n member (aux n)
      (originalTreeChildKeys split tracks π aux order leaf raw n) (order n) (raw n) (model n))
    (hChildren : ∀ n i, childInitialKeys n member split tracks π (model n) i =
      treeSourceKeys member split tracks π model leaf (n.childSource i))
    (hRaw : ∀ n, (model n).useRaw = (raw n).1 ∧ (model n).syndromeRaw = (raw n).2.1 ∧ (model n).decoderRaw = (raw n).2.2) :
    ∃ model' : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π',
      (∀ n, (model' n).final = (model n).final) ∧
      (∀ n, (model' n).useRaw = (raw n).1 ∧ (model' n).syndromeRaw = (raw n).2.1 ∧ (model' n).decoderRaw = (raw n).2.2) ∧
      OriginalTreeStrict split tracks π' aux order' leaf raw ∧
      (∀ n, OriginalNodeReplayMatches split tracks π' n member (aux n)
        (originalTreeChildKeys split tracks π' aux order' leaf raw n) (order' n) (raw n) (model' n)) ∧
      (∀ n i, childInitialKeys n member split tracks π' (model' n) i =
        treeSourceKeys member split tracks π' model' leaf (n.childSource i)) := by
  subst π' order'
  exact ⟨model,fun _ => rfl,hRaw,hValid,hMatch,hChildren⟩

private theorem originalTreePrefix_eq_raw {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π)
    (raw : CCZTreeNode depth → OriginalNodeRecords v)
    (hRaw : ∀ n, (model n).useRaw = (raw n).1 ∧ (model n).syndromeRaw = (raw n).2.1 ∧ (model n).decoderRaw = (raw n).2.2)
    (φ : QState ambient) :
    P.honestTreePrefix member split tracks π model (cczTreeNodeOrder depth).length φ =
      (cczTreeNodeOrder depth).foldl (fun q n => P.projectPlacedNode n member split tracks (raw n).1 (raw n).2.1 (raw n).2.2 q) φ := by
  unfold honestTreePrefix
  rw [List.take_length]
  apply congrArg (fun step => (cczTreeNodeOrder depth).foldl step φ)
  funext ψ n
  unfold honestTreeStep
  rw [(hRaw n).1,(hRaw n).2.1,(hRaw n).2.2]

/-- A complete strict original CCZ word produces the joint target
input and its Born weight on the same root-major placed node fold. -/
theorem targetOriginalCCZForest_onLedger {ambient lam gates reports : ℕ} {C : TargetCircuit} :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C)
      (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
      (run : NativeCCZRun v depth ambient) (hJobs : run.jobs = protocolPreparationJobs lam C)
      (hDepth : 0 < depth) (state : NativeCCZKeyState v) (_hPerm : B.perm = flatTrapPermutation run.π)
      (_hRoster : B.roster = run.roster) (_hOrders : run.orders = FourRosterReplay.secrets B.tapes)
      (secret : Fin (compiledTargetWord lam C).length → Fin 3 → Bool)
      (pads : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
      (resource : Fin (compiledTargetWord lam C).length → QState ambient)
      (support : Fin (compiledTargetWord lam C).length → Set (Fin ambient)),
    let roots := Fin (cczRootJobIndices run.jobs).length
    let chart := run.originalCCZReplayBlock B hJobs
    let aux (j : roots) (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := (chart j).originalPacketPad (.inr (n,a)) B.keyDigits
    let order (j : roots) (n : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :=
      run.orders.getD (cczUseControlJob (firstNodeJob (run.rootAt j).before n) i g) false
    let leaf (j : roots) (l : Fin (14^depth)) (r : Fin 3) := (chart j).originalPacketPad (.inl (l,r)) B.keyDigits
    let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
      ∃ L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans,
        B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
        pads q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
          (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) →
    (∀ i, TargetFrozenResourceAt i B run hJobs hDepth state (secret i) (resource i) (support i)) →
    (∀ i : TargetCCZIndex lam C, secret i.val = targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) run.orders) →
    (∀ i (x y : Qubits ambient), (∀ w ∈ support i, x w = y w) → resource i x = resource i y) →
    TargetResourceWithin B.place support →
    ∀ (raw : roots → CCZTreeNode depth → OriginalNodeRecords v) (member : roots → CCZPublicMembers depth)
      (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
      (model : ∀ (j : roots) (n : CCZTreeNode depth), HonestPlacedNodeReplay (v := v) n (member j) split tracks run.π),
    let keys j := treeSourceKeys (member j) split tracks run.π (model j) (leaf j)
    run.OriginalForestReportsStrict split tracks aux order leaf raw →
    (∀ j n, OriginalNodeReplayMatches split tracks run.π n (member j) (aux j n)
      (originalTreeChildKeys split tracks run.π (aux j) (order j) (leaf j) (raw j) n) (order j n) (raw j n) (model j n)) →
    (∀ j n i, childInitialKeys n (member j) split tracks run.π (model j n) i = keys j (n.childSource i)) →
    (∀ j n, (model j n).useRaw = (raw j n).1 ∧ (model j n).syndromeRaw = (raw j n).2.1 ∧ (model j n).decoderRaw = (raw j n).2.2) →
    run.OriginalCCZForestFrontier B hJobs member keys run.nodes state →
    ∀ (φ history : QState ambient),
      SupportedAwayFrom (forestSelectedWires B.place FourRosterReplay.isPreparedLeaf) history →
      (∀ x, φ x = forestSelectedProduct B.place FourRosterReplay.isPreparedLeaf (B.fourReplay gates reports hSlots).preparedLeaf x * history x) →
      let output := (List.finRange (cczRootJobIndices run.jobs).length).foldl (fun ψ j =>
        (cczTreeNodeOrder depth).foldl (fun q n => (chart j).projectPlacedNode n (member j) split tracks
          (raw j n).1 (raw j n).2.1 (raw j n).2.2 q) ψ) φ
      TargetInitializedJoint B.place resource support run.π pads output ∧
        bornWeight output = run.originalForestReportWeight split tracks aux order leaf raw * bornWeight φ := by
  intro μ v depth B hSlots run hJobs hDepth state hPerm hRoster hOrders secret pads resource support roots chart aux order leaf plans
    hZero hFrozen hSecret hSupport hWithin raw member split tracks model keys hValid hMatch hChildren hRaw hState φ history hHistory hInput output
  let e := targetOriginalCCZRootEquiv run hJobs
  let P := B.originalCCZRootLayout run hJobs
  let π (i : TargetCCZIndex lam C) := PreparationTreeKind.reportPerm v (P i).π
  let privateOrder (i : TargetCCZIndex lam C) := (P i).auxNodeOriginalOrder gates reports B.keyDigits hSlots
  have hAt (i : TargetCCZIndex lam C) := originalStrictTree_eliminateChartEquality split tracks
    (targetOriginalCCZRoot_reportPerm_eq B run hJobs hPerm i) (aux (e i))
    (targetOriginalCCZRoot_orders_eq B run hJobs hOrders hSlots i) (leaf (e i)) (raw (e i)) (member (e i))
    (model (e i)) (hValid (e i)) (hMatch (e i)) (hChildren (e i)) (hRaw (e i))
  let targetModel (i : TargetCCZIndex lam C) := (hAt i).choose
  have hTarget (i : TargetCCZIndex lam C) := (hAt i).choose_spec
  have hTargetOrder (i : TargetCCZIndex lam C) (n : CCZTreeNode depth) : (targetModel i n).order = privateOrder i n := by
    obtain ⟨data,he⟩ := (hTarget i).2.2.2.1 n
    exact (congrArg HonestPlacedNodeReplay.order he).trans data.raw_fields.2.2.2
  have hRootMember (i : TargetCCZIndex lam C) := (run.originalCCZForestFrontier_root B hJobs member keys hDepth state hState (e i)).1
  have hRootPads (i : TargetCCZIndex lam C) (r : Fin 3) :
      (P i).liveTreePad B.keyDigits state ((cczTreeRoot hDepth).retainedPacket (member (e i)) r) =
        (targetModel i (cczTreeRoot hDepth)).final (firstCandidateAddress r) :=
    ((run.originalCCZForestFrontier_root B hJobs member keys hDepth state hState (e i)).2 r).trans
      (congrFun ((hTarget i).1 (cczTreeRoot hDepth)).symm (firstCandidateAddress r))
  let act (ψ : QState ambient) (i : TargetCCZIndex lam C) :=
    (P i).honestTreePrefix (member (e i)) split tracks (π i) (targetModel i) (cczTreeNodeOrder depth).length ψ
  let ledgerAct (ψ : QState ambient) (j : roots) := (cczTreeNodeOrder depth).foldl (fun q n =>
    (chart j).projectPlacedNode n (member j) split tracks (raw j n).1 (raw j n).2.1 (raw j n).2.2 q) ψ
  have hAct : act = fun ψ i => ledgerAct ψ (e i) := by
    funext ψ i
    exact originalTreePrefix_eq_raw (P i) (member (e i)) split tracks (π i) (targetModel i) (raw (e i)) (hTarget i).2.1 ψ
  have hFold : (targetOriginalCCZSchedule lam C).foldl act φ = output := by
    rw [hAct]
    exact targetOriginalCCZSchedule_fold_ledger run hJobs ledgerAct φ
  have hJoint := targetOriginalCCZForest_fold B hSlots run hJobs hDepth state hPerm hRoster.symm hOrders secret pads resource support
    hZero hFrozen hSecret hSupport hWithin (member ∘ e) split tracks targetModel
    (fun i n => ((hTarget i).2.2.2.1 n).prepared.1)
    (fun i n => ((hTarget i).2.2.2.1 n).prepared.2.1)
    (fun i n => ((hTarget i).2.2.2.1 n).placedInactive (P i)) (fun i n j g => congrFun (congrFun (hTargetOrder i n) j) g)
    (fun i => (hTarget i).2.2.2.2) hRootMember hRootPads φ history hHistory hInput
  have hMass := targetOriginalCCZForest_strict_weight B hSlots run hJobs hDepth state hPerm hRoster.symm hOrders secret resource support
    hFrozen hSecret hSupport hWithin (raw ∘ e) (member ∘ e) split tracks targetModel
    (fun i => (hTarget i).2.2.1) (fun i => (hTarget i).2.2.2.1) (fun i => (hTarget i).2.2.2.2)
    hRootMember hRootPads φ history hHistory hInput
  rw [← hFold]
  refine ⟨hJoint,?_⟩
  rw [originalForestReportWeight_targetOrder B run hJobs hPerm hOrders hSlots split tracks raw]
  exact hMass

end

end QSampVerif


