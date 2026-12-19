-- Prove2me | Definitions.hex_c1.hex_7f.Def_CVQC_CCZ_a00a69e4a3
-- name    : CVQC_CCZ_a00a69e4a3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:11:06.300102+00:00
-- url     : https://prove2.me/theorems/c17fcaca-3c0e-5a6d-b89d-163a67e1e1f6
-- title:
--   CCZ Native Original Frontier Mass
-- statement:
--   - **CCZ Native Original Frontier Mass.** The next physical branch in a strict original tree multiplies the weight of its incoming frontier by the coefficient of its raw reports. Retired wires and all future preparations keep their incoming weight.
--   - **CCZ Native Original Strict Tree Mass.** The complete chronological product includes each physical node exactly once.
--   - **CCZ Literal Forest Fold.** Group the literal node ledger by original root, preserving the child-first order inside every tree.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierMass.lean), [Lem_QSampVerif_CCZNativeOriginalStrictTreeMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalStrictTreeMass.lean), [Lem_QSampVerif_ProtocolCCZLiteralForestFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZLiteralForestFold.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierMass.lean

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
import Definitions.hex_31.hex_4a.Def_CVQC_CCZ_200aeb7296
import Definitions.hex_10.hex_b8.Def_CVQC_CCZ_8fd776ec03
import Definitions.hex_42.hex_17.Def_CVQC_CCZ_b23fb2b775
import Definitions.hex_92.hex_4d.Def_CVQC_CCZ_ec7bff8210
import Definitions.hex_d3.hex_ec.Def_CVQC_CCZ_de18758783
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierMass


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The next physical branch in a strict original tree multiplies the
weight of its incoming frontier by the coefficient of its raw reports.
Retired wires and all future preparations keep their incoming weight. -/
theorem originalTreeFrontier_step_weight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (leafKeys : Fin (14^depth) → RegisterKeys v 3) {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExternal : P.TreeExternal member external)
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (decoded : Fin 14 → UseDecodedRecord)
    (final : RegisterKeys v 42) (c : ℂ) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots node
    ∀ (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tr π),
    (∀ i, child i = treeSourceKeys member split tr π R leafKeys (node.childSource i)) →
    ∀ (hUse : ∀ i, OriginalUseDecoded split tr π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i))
      (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (decoded i).2.2) (order i))
      (_hSyndrome : zeroSyndromeAccepted v π
        (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded))) raw.2.1)
      (hDecoder : decoderFramePrefix π (originalNodeDecoderKeys K) raw.2.2
        (runThreeBlockCnotKeys outerDecoderGates
          (syndromeDataKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tr π K child decoded)))) 11 = some (final,c)),
    let localModel := originalNodeReplay node member split tr π K child decoded order raw.1 raw.2.1 raw.2.2 final c
      (fun i => by rw [originalNodeUsePads,hMember]; exact hUse i) hMember hDecoder
    R node = localModel →
    ∀ (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78)
      (decoder : (Fin 14 → UseBankReports v) → SyndromeRegisters (Report v) → DecoderPairKeys v),
    syndrome raw.1 = originalNodeSyndromeKeys node member split tr π K child decoded →
    decoder raw.1 raw.2.1 = originalNodeDecoderKeys K →
    let input := P.treeFrontierState member split tr π R leafKeys done (node :: future) ρ external
    bornWeight (P.honestTreeStep member split tr π R node input) =
      originalNodeRecordWeight split tr π order K (originalNodeUseInput K child) syndrome decoder raw * bornWeight input := by
  intro π K order R hChild hUse hMember hSyndrome hDecoder localModel hModel syndrome decoder hs hd input
  have hKeys (i : Fin 14) : childInitialKeys node member split tr π (R node) i =
      treeSourceKeys member split tr π R leafKeys (node.childSource i) :=
    (congrArg (fun M => childInitialKeys node member split tr π M i) hModel).trans
      ((originalNodeReplay_child node member split tr π K child decoded order raw.1 raw.2.1 raw.2.2 final c _ hMember hDecoder i).trans
        (hChild i))
  let outside : QState ambient := fun x =>
    (∏ s ∈ cczLiveSources done \ node.childSources, P.treeSourceColumn member split tr π R leafKeys s x) *
      (P.treeFreshAmplitude member split tr π R future x * (ρ x * external x))
  let η := outside ∘ P.outsideNodeLift member node
  have hInput : input = P.honestPlacedNodeInput node member split tr π localModel η :=
    (P.honestTreeFrontier_nodeInput member split tr π R leafKeys hOrder hKeys ρ external hρ hExternal).2.trans
      (congrArg (fun M => P.honestPlacedNodeInput node member split tr π M η) hModel)
  have hBorn := P.originalPreparedNodeInput_weight gates reports hDigits hSlots node member π child η
  change bornWeight (fun x =>
    (∏ i : Fin 14, authenticatedMagicColumn π (child i) (fun r => P.decoderPacketReport x (node.childPacket member i r))) *
      ((∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x) * η (P.outsideNodeWord node member x))) = _ at hBorn
  have hPrep := P.originalNodeReplayInput_eq gates reports hDigits hSlots node member split tr child decoded
    raw final c η hUse hMember hDecoder
  have hIncoming := (congrArg bornWeight (hInput.trans hPrep)).trans hBorn
  have hProject := congrArg (fun (M : HonestPlacedNodeReplay (v := v) node member split tr π) =>
    P.projectPlacedNode node member split tr M.useRaw M.syndromeRaw M.decoderRaw input) hModel
  have hAct : P.honestTreeStep member split tr π R node input =
      P.projectPlacedNode node member split tr raw.1 raw.2.1 raw.2.2
        (P.honestPlacedNodeInput node member split tr π localModel η) :=
    hProject.trans (congrArg (P.projectPlacedNode node member split tr raw.1 raw.2.1 raw.2.2) hInput)
  have hBranch := P.originalNodeReplay_branch_weight node member split tr π K child decoded order raw final c
    hUse hMember hSyndrome hDecoder η syndrome decoder hs hd
  exact (congrArg bornWeight hAct).trans (hBranch.trans (congrArg (_ * ·) hIncoming.symm))

/-- Compose the physical frontier weights in the original bottom-up
order, retaining the incoming mass of the whole physical branch. -/
theorem honestTreePrefix_weight (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tr π) (leafKeys : Fin (14^depth) → RegisterKeys v 3)
    (external : QState ambient) (hExternal : P.TreeExternal member external)
    (hKeys : ∀ n i, childInitialKeys n member split tr π (R n) i =
      treeSourceKeys member split tr π R leafKeys (n.childSource i))
    (w : CCZTreeNode depth → ℝ)
    (hLocal : ∀ {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth},
      cczTreeNodeOrder depth = done ++ node :: future →
      ∀ (ρ : QState ambient), P.TreeResidueSupported member done ρ →
      let incoming := P.treeFrontierState member split tr π R leafKeys done (node :: future) ρ external
      bornWeight (P.honestTreeStep member split tr π R node incoming) = w node * bornWeight incoming)
    (k : ℕ) (hk : k ≤ (cczTreeNodeOrder depth).length) :
    let order := cczTreeNodeOrder depth
    let initial := P.treeFrontierState member split tr π R leafKeys [] order (fun _ => 1) external
    bornWeight (P.honestTreePrefix member split tr π R k initial) =
      ((order.take k).map w).prod * bornWeight initial := by
  intro order initial
  induction k with
  | zero => simp [honestTreePrefix]
  | succ k ih =>
    have hlt : k < order.length := hk
    let n := order[k]
    let done := order.take k
    let future := order.drop (k+1)
    have hTake : order.take (k+1) = done ++ [n] := List.take_succ_eq_append_getElem hlt
    have hDrop : order.drop k = n :: future := List.drop_eq_getElem_cons hlt
    have hOrder : cczTreeNodeOrder depth = done ++ n :: future :=
      (List.take_append_drop k order).symm.trans (congrArg (done ++ ·) hDrop)
    obtain ⟨ρ,hρ,hState⟩ := P.honestTreePrefix_frontier member split tr π R leafKeys external hExternal hKeys k hlt.le
    change P.honestTreePrefix member split tr π R k initial = _ at hState
    rw [hDrop] at hState
    have hStep : P.honestTreePrefix member split tr π R (k+1) initial =
        P.honestTreeStep member split tr π R n (P.honestTreePrefix member split tr π R k initial) := by
      change (order.take (k+1)).foldl (fun ψ u => P.honestTreeStep member split tr π R u ψ) initial = _
      rw [hTake,List.foldl_append]
      rfl
    rw [hStep,hState,hLocal hOrder ρ hρ,← hState,ih hlt.le,hTake,List.map_append,List.prod_append]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    ring

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalStrictTreeMass


set_option autoImplicit false
set_option maxRecDepth 2300
set_option maxHeartbeats 220000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical

attribute [local irreducible] originalUseDecodedCandidate originalNodeDecodedCandidates originalTreeChildKeys

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The complete chronological product includes each physical node
exactly once. -/
theorem cczTreeNodeOrder_prod (w : CCZTreeNode depth → ℝ) :
    ((cczTreeNodeOrder depth).map w).prod = ∏ n, w n := by
  have hFull : (cczTreeNodeOrder depth).toFinset = Finset.univ := by
    ext n
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact cczTreeNodeOrder_mem n
  rw [← List.prod_toFinset w (cczTreeNodeOrder_nodup depth),hFull]

private theorem cvqcPrivate2_originalNodeReplayData_replay_eq
    {node : CCZTreeNode depth} {member : CCZPublicMembers depth}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {π : Equiv.Perm (Positions v)}
    {K : CCZNodeAuxPacket → Pad (Positions v)} {child : Fin 14 → RegisterKeys v 3}
    {order : Fin 14 → Fin 3 → Bool} {raw : OriginalNodeRecords v} {decoded : Fin 14 → UseDecodedRecord}
    (data : OriginalNodeReplayData split tracks π node member K child order raw decoded)
    (hUse : ∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)) :
    data.replay = originalNodeReplay node member split tracks π K child decoded order raw.1 raw.2.1 raw.2.2 data.final data.scalar
      (fun i => by rw [originalNodeUsePads,data.member_eq i]; exact hUse i) data.member_eq data.decoder_eq := rfl

private theorem cvqcPrivate2_originalNodeStrict_syndromeAccepted
    {node : CCZTreeNode depth} {member : CCZPublicMembers depth}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2} {π : Equiv.Perm (Positions v)}
    {K : CCZNodeAuxPacket → Pad (Positions v)} {child : Fin 14 → RegisterKeys v 3}
    {order : Fin 14 → Fin 3 → Bool} {raw : OriginalNodeRecords v}
    (hStrict : OriginalNodeStrictReplayAt split tracks π order K child node raw)
    (hDerived : member node = originalNodeDerivedMembers split tracks π order K child raw.1) :
    let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
    zeroSyndromeAccepted v π
      (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1 := by
  intro decoded
  have hSyndromeKeys := originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 member hDerived
  exact Eq.mpr (congrArg (fun s => zeroSyndromeAccepted v π (syndromeReportKeys (runSyndromeKeys s)) raw.2.1) hSyndromeKeys) hStrict.2.1

private theorem cvqcPrivate2_originalTreeFrontier_dataWeight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (leaf : Fin (14^depth) → RegisterKeys v 3) {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExternal : P.TreeExternal member external)
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) (decoded : Fin 14 → UseDecodedRecord) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots node
    ∀ (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    (∀ i, child i = treeSourceKeys member split tracks π model leaf (node.childSource i)) →
    ∀ (data : OriginalNodeReplayData split tracks π node member K child order raw decoded),
    model node = data.replay →
    (∀ i, OriginalUseDecoded split tracks π i (order i) K (originalNodeUseInput K child i) (raw.1 i) (decoded i)) →
    zeroSyndromeAccepted v π
      (syndromeReportKeys (runSyndromeKeys (originalNodeSyndromeKeys node member split tracks π K child decoded))) raw.2.1 →
    ∀ (syndrome : (Fin 14 → UseBankReports v) → RegisterKeys v 78),
    syndrome raw.1 = originalNodeSyndromeKeys node member split tracks π K child decoded →
    let input := P.treeFrontierState member split tracks π model leaf done (node :: future) ρ external
    bornWeight (P.honestTreeStep member split tracks π model node input) =
      originalNodeRecordWeight split tracks π order K (originalNodeUseInput K child)
        syndrome (fun _ _ => originalNodeDecoderKeys K) raw * bornWeight input := by
  intro π K order model hChild data hModel hUse hSyndrome syndrome hs input
  exact P.originalTreeFrontier_step_weight gates reports hDigits hSlots member split tracks leaf hOrder ρ external hρ hExternal
    child raw decoded data.final data.scalar model hChild hUse data.member_eq hSyndrome data.decoder_eq
    (hModel.trans (cvqcPrivate2_originalNodeReplayData_replay_eq data hUse)) syndrome (fun _ _ => originalNodeDecoderKeys K) hs rfl

private theorem cvqcPrivate2_originalTreeFrontier_strictWeight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (leaf : Fin (14^depth) → RegisterKeys v 3) {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExternal : P.TreeExternal member external)
    (child : Fin 14 → RegisterKeys v 3) (raw : OriginalNodeRecords v) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots node
    ∀ (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    (∀ i, child i = treeSourceKeys member split tracks π model leaf (node.childSource i)) →
    OriginalNodeStrictReplayAt split tracks π order K child node raw →
    OriginalNodeReplayMatches split tracks π node member K child order raw (model node) →
    let input := P.treeFrontierState member split tracks π model leaf done (node :: future) ρ external
    bornWeight (P.honestTreeStep member split tracks π model node input) =
      originalNodeRecordWeight split tracks π order K (originalNodeUseInput K child)
        (originalNodeDerivedSyndrome split tracks π order K child node) (fun _ _ => originalNodeDecoderKeys K) raw * bornWeight input := by
  intro π K order model hChild hStrict hMatch input
  let decoded := originalNodeDecodedCandidates split tracks π order K child raw.1
  have hDerived := hMatch.members
  have hUse := originalNodeStrict_use hStrict
  let data := hMatch.choose
  have hSyndromeKeys := originalNodeSyndromeKeys_eq_derived split tracks π order K child node raw.1 member hDerived
  have hSyndrome := cvqcPrivate2_originalNodeStrict_syndromeAccepted hStrict hDerived
  exact P.cvqcPrivate2_originalTreeFrontier_dataWeight gates reports hDigits hSlots member split tracks leaf hOrder ρ external hρ hExternal
    child raw decoded model hChild data hMatch.choose_spec hUse hSyndrome
    (originalNodeDerivedSyndrome split tracks π order K child node) hSyndromeKeys.symm

/-- The physical prefix of the strict original tree has exactly the
product of the chronological raw coefficients at its completed nodes. -/
theorem originalStrictTreePrefix_weight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : CCZTreeNode depth → OriginalNodeRecords v) (external : QState ambient)
    (hExternal : P.TreeExternal member external) (k : ℕ) (hk : k ≤ (cczTreeNodeOrder depth).length) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (n,a)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots
    let leaf (l : Fin (14^depth)) (r : Fin 3) := P.originalPacketPad (.inl (l,r)) hDigits
    OriginalTreeStrict split tracks π K order leaf raw →
    ∀ (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    (∀ n i, childInitialKeys n member split tracks π (model n) i = treeSourceKeys member split tracks π model leaf (n.childSource i)) →
    (∀ n, OriginalNodeReplayMatches split tracks π n member (K n) (originalTreeChildKeys split tracks π K order leaf raw n)
      (order n) (raw n) (model n)) →
    let initial := fun x => P.physicalRootSeed member split tracks π model leaf x * external x
    bornWeight (P.honestTreePrefix member split tracks π model k initial) =
      (((cczTreeNodeOrder depth).take k).map (fun n => originalTreeNodeRecordWeight split tracks π K order leaf raw n (raw n))).prod * bornWeight initial := by
  intro π K order leaf hValid model hKeys hModel initial
  let w (n : CCZTreeNode depth) := originalTreeNodeRecordWeight split tracks π K order leaf raw n (raw n)
  have hInitial : P.treeFrontierState member split tracks π model leaf [] (cczTreeNodeOrder depth) (fun _ => 1) external = initial := by
    funext x
    simp only [treeFrontierState,physicalRootSeed,initial,one_mul,mul_assoc]
  rw [← hInitial]
  refine P.honestTreePrefix_weight member split tracks π model leaf external hExternal hKeys w (fun {done future node} hOrder ρ hρ => ?_) k hk
  let r := raw node
  let child := originalTreeChildKeys split tracks π K order leaf raw node
  have hStrict : OriginalNodeStrictReplayAt split tracks π (order node) (K node) child node r := by
    apply (originalNodeStrictResult_isSome split tracks π (order node) (K node) child node r).mp
    rw [← originalTreeNodeResult_eq split tracks π K order leaf raw node]
    exact hValid node
  have hMatch := hModel node
  have hChild (i : Fin 14) : child i = treeSourceKeys member split tracks π model leaf (node.childSource i) :=
    (hMatch.child i).symm.trans (hKeys node i)
  exact P.cvqcPrivate2_originalTreeFrontier_strictWeight gates reports hDigits hSlots member split tracks leaf hOrder ρ external
    hρ hExternal child r model hChild hStrict hMatch

/-- On a complete original root, the physical Born factor is the
product over that tree's strict chronological raw reports. -/
theorem originalStrictTree_weight (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (raw : CCZTreeNode depth → OriginalNodeRecords v) (external : QState ambient)
    (hExternal : SupportedAwayFrom (Set.range P.place) external) :
    let π := PreparationTreeKind.reportPerm v P.π
    let K (n : CCZTreeNode depth) (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (n,a)) hDigits
    let order := P.auxNodeOriginalOrder gates reports hDigits hSlots
    let leaf (l : Fin (14^depth)) (r : Fin 3) := P.originalPacketPad (.inl (l,r)) hDigits
    OriginalTreeStrict split tracks π K order leaf raw →
    ∀ (model : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks π),
    (∀ n i, childInitialKeys n member split tracks π (model n) i = treeSourceKeys member split tracks π model leaf (n.childSource i)) →
    (∀ n, OriginalNodeReplayMatches split tracks π n member (K n) (originalTreeChildKeys split tracks π K order leaf raw n)
      (order n) (raw n) (model n)) →
    let initial := fun x => P.physicalRootSeed member split tracks π model leaf x * external x
    bornWeight (P.honestTreePrefix member split tracks π model (cczTreeNodeOrder depth).length initial) =
      (∏ n, originalTreeNodeRecordWeight split tracks π K order leaf raw n (raw n)) * bornWeight initial := by
  intro π K order leaf hValid model hKeys hModel initial
  have hTreeExternal : P.TreeExternal member external := by
    intro node x y hxy
    apply hExternal
    intro w hw
    apply hxy
    rintro ⟨p,q,_,h⟩
    exact hw ⟨(p,q),h⟩
  simpa only [List.take_length,cczTreeNodeOrder_prod] using P.originalStrictTreePrefix_weight gates reports hDigits hSlots
    member split tracks raw external hTreeExternal (cczTreeNodeOrder depth).length le_rfl hValid model hKeys hModel

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZLiteralForestFold


set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeEvalProgram

/-- Group the literal node ledger by original root, preserving the
child-first order inside every tree. -/
theorem literalForestNodeFold {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    {σ : Type*} (step : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → σ → σ) (seed : σ) :
    (List.finRange R.nodes).foldl (fun s i => let j := R.literalForestNodeEquiv.symm i; step j.1 j.2 s) seed =
      (List.finRange (cczRootJobIndices R.jobs).length).foldl
        (fun s j => (cczTreeNodeOrder depth).foldl (fun t node => step j node t) s) seed := by
  let Roots := Fin (cczRootJobIndices R.jobs).length
  let e := cczTreeNodeOrdinalEquiv depth
  let flat (i : Fin R.nodes) : σ → σ := let j := R.literalForestNodeEquiv.symm i; step j.1 j.2
  let group (j : Roots) := (cczTreeNodeOrder depth).map (step j)
  have hRows : List.ofFn flat = (List.ofFn group).flatten := by
    change List.ofFn (n := (cczRootJobIndices R.jobs).length*cczDistillationNodes depth) flat = _
    rw [List.ofFn_mul flat]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    change List.ofFn _ = (cczTreeNodeOrder depth).map (step j)
    rw [cczTreeNodeOrder_eq_finRange,List.map_map,← List.ofFn_eq_map]
    apply congrArg List.ofFn
    funext k
    let idx : Fin R.nodes := finProdFinEquiv (j,k)
    have hAt : (⟨j.val*cczDistillationNodes depth+k.val,by
      have h := idx.isLt
      change k.val+cczDistillationNodes depth*j.val < R.nodes at h
      rwa [Nat.mul_comm,Nat.add_comm]⟩ : Fin R.nodes) = idx := Fin.ext (by
        change j.val*cczDistillationNodes depth+k.val = k.val+cczDistillationNodes depth*j.val
        ac_rfl)
    change flat ⟨j.val*cczDistillationNodes depth+k.val,_⟩ = step j (e.symm k)
    have hIndex : R.literalForestNodeEquiv (j,e.symm k) = idx := by
      rw [literalForestNodeEquiv_apply]
      exact congrArg (fun q => finProdFinEquiv (j,q)) (e.apply_symm_apply k)
    exact (congrArg flat hAt).trans (congrArg (fun q : Roots × CCZTreeNode depth => step q.1 q.2)
      ((congrArg R.literalForestNodeEquiv.symm hIndex).symm.trans (R.literalForestNodeEquiv.symm_apply_apply _)))
  have hFold := congrArg (fun rows : List (σ → σ) => rows.foldl (fun s f => f s) seed) hRows
  rw [List.ofFn_eq_map,List.foldl_map,List.ofFn_eq_map,← List.flatMap_def,List.foldl_flatMap] at hFold
  simpa only [flat,group,List.foldl_map] using hFold

/-- Applying the original flat quantum record ledger agrees with
replaying each complete physical tree in the active root order. -/
theorem literalForestRecordFold {v depth ambient gates reports : ℕ} (R : NativeCCZRun v depth ambient)
    (record : Fin R.nodes → Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports)
    (step : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → QState ambient → QState ambient)
    (hNode : ∀ j node ψ, (List.ofFn (record (R.literalForestNodeEquiv (j,node)))).foldl sharedEvalCoreStep ψ = step j node ψ)
    (ψ : QState ambient) :
    (List.ofFn ((R.literalNodeReplyTable (SharedEvalRecord ambient gates reports)).symm record)).foldl sharedEvalCoreStep ψ =
      (List.finRange (cczRootJobIndices R.jobs).length).foldl
        (fun φ j => (cczTreeNodeOrder depth).foldl (fun q n => step j n q) φ) ψ := by
  rw [R.literalNodeRecordFold]
  refine Eq.trans ?_ (R.literalForestNodeFold step ψ)
  have h (a : QState ambient) (i : Fin R.nodes) :
      (List.ofFn (record i)).foldl sharedEvalCoreStep a =
        let j := R.literalForestNodeEquiv.symm i; step j.1 j.2 a := by
    obtain ⟨⟨j,n⟩,rfl⟩ := R.literalForestNodeEquiv.surjective i
    simpa only [Equiv.symm_apply_apply] using hNode j n a
  exact congrArg (fun f => (List.finRange R.nodes).foldl f ψ) (funext fun a => funext fun i => h a i)

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


