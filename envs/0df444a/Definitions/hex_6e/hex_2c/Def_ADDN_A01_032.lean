-- Prove2me | Definitions.hex_6e.hex_2c.Def_ADDN_A01_032
-- name    : ADDN_A01_032
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:23:56.771062+00:00
-- url     : https://prove2.me/theorems/6e2c76ce-54b1-5949-bdcb-8f5de5db8a45
-- title:
--   ADDN library part A01_032
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.DagSemanticsValidityImport`, `Counting.DagSemanticsValidity`, `Counting.DagSemanticsValidityIteration`, `Counting.DagSemanticsPhysical`, `Counting.StackProtocolBottomRead`, `Counting.StackVistaRawRead`, `Counting.DagAddCountSpec`, `Counting.DagAddCountFold`, `Counting.DagCanonicalBounds`, `Counting.DagUpdateSizeBounds`, `Counting.DagUpdateEncodingBounds`, `Counting.StackDagReadForward`, `Counting.DagInternListSpec`, `Counting.DagRawValidity`, `Counting.DagRawIdentity`, `Counting.StackDagSortRecord`, `Counting.StackDagCanonicalCollectEmit`, `Counting.StackDagCanonicalCollectSelect`, `Counting.DagKeyOrder`, `Counting.DagKeySort`, `Counting.DagCanonicalSortSpec`, `Counting.DagSortInsertionSpec`, `Counting.DagCanonicalRecordsSpec`, `Counting.StackLookupHead` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem intern_index_covered (nodes : Array Node) (node : Node)
    (j : Nat) (inside : j < (intern nodes node).1.size) :
    j < nodes.size ∨ j = (intern nodes node).2 := by
  unfold intern at inside ⊢
  split at inside <;> rename_i found
  · exact Or.inl inside
  · simp only [Array.size_push] at inside
    omega
theorem importVista_covered (pool : Array Node) (source : Vista)
    (j : Nat) (inside : j < (importVista pool source).1.size) :
    j < pool.size ∨ ∃ i, i < source.nodes.size ∧
      (importVista pool source).2[i]?.getD 0 = j := by
  rcases source with ⟨⟨nodes⟩, bottom⟩
  induction nodes using List.reverseRecOn generalizing j with
  | nil => exact Or.inl inside
  | append_singleton nodes node ih =>
      let previous : Vista := ⟨⟨nodes⟩, bottom⟩
      have pushed : (⟨nodes ++ [node]⟩ : Array Node) = previous.nodes.push node := by
        apply Array.ext'
        simp [previous]
      rw [pushed, importVista_push] at inside ⊢
      let before := importVista pool previous
      let next := intern before.1 (referenceMap before.2 node)
      have mapSize : before.2.size = previous.nodes.size := importVista_mapping_size pool previous
      change j < next.1.size at inside
      change j < pool.size ∨ ∃ i, i < (previous.nodes.push node).size ∧
        (before.2.push next.2)[i]?.getD 0 = j
      rcases intern_index_covered before.1 (referenceMap before.2 node) j inside with old | equal
      · rcases ih j old with poolOld | ⟨i, hi, heq⟩
        · exact Or.inl poolOld
        · change i < previous.nodes.size at hi
          change before.2[i]?.getD 0 = j at heq
          refine Or.inr ⟨i, by simp only [Array.size_push]; omega, ?_⟩
          have mapInside : i < before.2.size := by rw [mapSize]; exact hi
          simpa only [Array.getElem?_push_lt mapInside, Array.getElem?_eq_getElem mapInside] using heq
      · refine Or.inr ⟨previous.nodes.size, by simp, ?_⟩
        rw [← mapSize, Array.getElem?_push_size, Option.getD_some]
        exact equal.symm
theorem addCount_old_mem (key count : Nat) (bundles : List (Nat × Nat))
    (edge : Nat × Nat) (member : edge ∈ bundles) (positive : 0 < edge.2) :
    ∃ result ∈ addCount key count bundles, result.1 = edge.1 := by
  have appears : edge.1 ∈ bundleMessages id (addCount key count bundles) := by
    rw [bundleMessages_addCount]
    exact Multiset.mem_add.mpr (Or.inr ((mem_bundleMessages _ _ _).mpr ⟨edge, member, positive, rfl⟩))
  obtain ⟨result, hr, _, equal⟩ := (mem_bundleMessages _ _ _).mp appears
  exact ⟨result, hr, equal⟩
theorem addCount_new_mem (key count : Nat) (bundles : List (Nat × Nat)) (positive : 0 < count) :
    ∃ result ∈ addCount key count bundles, result.1 = key := by
  have appears : key ∈ bundleMessages id (addCount key count bundles) := by
    rw [bundleMessages_addCount]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt positive, rfl⟩))
  obtain ⟨result, hr, _, equal⟩ := (mem_bundleMessages _ _ _).mp appears
  exact ⟨result, hr, equal⟩
def MergeReachable (ownBottom : Nat) (state : MergeState) : Prop :=
  ∀ j, j < state.1.size → DagReach ⟨state.1, 0⟩ ownBottom j ∨
    ∃ edge ∈ state.2, DagReach ⟨state.1, 0⟩ edge.1 j
theorem mergeMessage_reachable (ownBottom : Nat) (state : MergeState) (message : Vista × Nat)
    (reachable : MergeReachable ownBottom state) (sparse : Sparse state.2)
    (valid : message.1.valid = true) (positive : 0 < message.2) :
    MergeReachable ownBottom (mergeMessage state message) := by
  let imported := importVista state.1 message.1
  let index := imported.2[message.1.bottom]?.getD 0
  have correct := importVista_correct state.1 message.1 (topological_of_valid _ valid)
  have bottomEdge : ∃ edge ∈ addCount index message.2 state.2, edge.1 = index :=
    addCount_new_mem _ _ _ positive
  intro j hj
  change j < imported.1.size at hj
  change DagReach ⟨imported.1, 0⟩ ownBottom j ∨
    ∃ edge ∈ addCount index message.2 state.2, DagReach ⟨imported.1, 0⟩ edge.1 j
  rcases importVista_covered state.1 message.1 j hj with old | ⟨i, hi, equal⟩
  · rcases reachable j old with own | ⟨edge, he, reach⟩
    · exact Or.inl (own.extends correct.2.1 correct.1)
    · obtain ⟨result, hr, key⟩ := addCount_old_mem index message.2 state.2 edge he (sparse.2 edge he)
      exact Or.inr ⟨result, hr, key ▸ reach.extends correct.2.1 correct.1⟩
  · have reach := (allReachable_of_valid message.1 valid i hi).relabels imported.2
      (nodesValid_of_valid message.1 valid) correct.2.2.2 correct.2.2.1
    rw [equal] at reach
    obtain ⟨edge, he, key⟩ := bottomEdge
    exact Or.inr ⟨edge, he, key ▸ reach⟩
theorem mergeMessages_valid_reachable (ownBottom : Nat) (state : MergeState)
    (received : List (Vista × Nat))
    (validNodes : NodesValid ⟨state.1, 0⟩) (sparse : Sparse state.2)
    (reachable : MergeReachable ownBottom state)
    (valid : ∀ message ∈ received, message.1.valid = true ∧ 0 < message.2) :
    NodesValid ⟨(received.foldl mergeMessage state).1, 0⟩ ∧
    Sparse (received.foldl mergeMessage state).2 ∧
    MergeReachable ownBottom (received.foldl mergeMessage state) := by
  induction received generalizing state with
  | nil => exact ⟨validNodes, sparse, reachable⟩
  | cons message rest ih =>
      obtain ⟨messageValid, positive⟩ := valid message (by simp)
      exact ih (mergeMessage state message)
        (importVista_nodesValid state.1 message.1 validNodes (nodesValid_of_valid _ messageValid))
        (sparse_addCount _ _ _ sparse)
        (mergeMessage_reachable ownBottom state message reachable sparse messageValid positive)
        (fun m hm => valid m (by simp [hm]))
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem rawUpdate_valid_properties (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (valid : old.valid = true)
    (receivedValid : ∀ message ∈ received, message.1.valid = true ∧ 0 < message.2 ∧
      (message.1.node message.1.bottom).level = (old.node old.bottom).level) :
    NodesValid (rawUpdate old received outdegree) ∧ AllReachable (rawUpdate old received outdegree) := by
  let depth := (old.node old.bottom).level
  let start := importVista #[] old
  let ownBottom := start.2[old.bottom]?.getD 0
  let merged := received.foldl mergeMessage (start.1, [])
  let node : Node := ⟨depth+1, some ownBottom, (old.node old.bottom).leader, outdegree, merged.2⟩
  let result : Vista := ⟨merged.1.push node, merged.1.size⟩
  have inside : old.bottom < old.nodes.size := by
    simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  have imported := importVista_correct #[] old (topological_of_valid _ valid)
  have startNodes : NodesValid ⟨start.1, 0⟩ :=
    importVista_nodesValid #[] old (by intro i hi; simp at hi) (nodesValid_of_valid _ valid)
  have startReach : MergeReachable ownBottom (start.1, []) := by
    intro j hj
    rcases importVista_covered #[] old j hj with impossible | ⟨i, hi, equal⟩
    · simp at impossible
    · left
      change start.2[i]?.getD 0 = j at equal
      have reach := (allReachable_of_valid old valid i hi).relabels start.2
        (nodesValid_of_valid _ valid) imported.2.2.2 imported.2.2.1
      simpa only [equal] using reach
  have mergedSafe := mergeMessages_valid_reachable ownBottom (start.1, []) received
    startNodes (by simp [Sparse]) startReach
    (fun m hm => ⟨(receivedValid m hm).1, (receivedValid m hm).2.1⟩)
  have startInvariant : PoolInvariant depth (start.1, []) :=
    ⟨importVista_wellFormed #[] old (by intro i hi; simp at hi)
        (wellFormed_of_valid _ valid) (topological_of_valid _ valid),
      importVista_baseClean #[] old (by intro n hn; simp at hn) (baseClean_of_valid _ valid),
      by intro edge he; contradiction⟩
  have mergedCorrect := mergeMessages_correct depth received (start.1, []) startInvariant
    (fun m hm => ⟨(receivedValid m hm).1, (receivedValid m hm).2.2⟩)
  have ownInside : ownBottom < start.1.size := imported.2.2.1 old.bottom inside
  have ownMerged : ownBottom < merged.1.size := ownInside.trans_le mergedCorrect.size
  have ownFields : ((Vista.mk merged.1 0).node ownBottom).level = depth ∧
      ((Vista.mk merged.1 0).node ownBottom).leader = (old.node old.bottom).leader := by
    rw [mergedCorrect.extension ownBottom ownInside, imported.2.2.2 old.bottom inside]
    exact ⟨rfl, rfl⟩
  have ready : NodeReady ⟨merged.1, 0⟩ node := by
    right
    refine ⟨by simp [node], ownBottom, rfl, ownMerged,
      congrArg (·+1) ownFields.1, ownFields.2, countsSorted_of_sparse _ mergedSafe.2.1, ?_⟩
    intro edge he
    obtain ⟨hei, hel⟩ := mergedCorrect.invariant.incomingAt edge he
    exact ⟨hei, congrArg (·+1) hel⟩
  have validResult : NodesValid result :=
    nodesValid_push ⟨merged.1, merged.1.size⟩ node mergedSafe.1 ready
  have extension : Extends ⟨merged.1, 0⟩ result := fun i hi => node_push_old _ _ _ _ hi
  have size : merged.1.size ≤ result.nodes.size := by simp [result]
  have bottomInside : result.bottom < result.nodes.size := by simp [result]
  have ownReach : DagReach result result.bottom ownBottom := by
    apply DagReach.parent .root bottomInside
    rw [node_push_last]
  have reachableResult : AllReachable result := by
    intro j hj
    have le : j ≤ merged.1.size := Nat.le_of_lt_succ (by simpa only [result, Array.size_push] using hj)
    rcases lt_or_eq_of_le le with old | rfl
    · rcases mergedSafe.2.2 j old with own | ⟨edge, he, reach⟩
      · exact ownReach.trans (own.extends extension size)
      · have edgeReach : DagReach result result.bottom edge.1 := by
          apply DagReach.incoming .root bottomInside
          rw [node_push_last]
          exact he
        exact edgeReach.trans (reach.extends extension size)
    · exact .root
  exact ⟨validResult, reachableResult⟩
theorem updateVista_valid (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (next : Vista) (success : updateVista? old received outdegree = some next) : next.valid = true := by
  have valid : old.valid = true := by
    cases hv : old.valid with
    | false => simp [updateVista?, hv] at success
    | true => rfl
  have check : received.all (fun message => message.2 > 0 && message.1.valid &&
      (message.1.node message.1.bottom).level == (old.node old.bottom).level) = true := by
    cases hr : received.all (fun message => message.2 > 0 && message.1.valid &&
        (message.1.node message.1.bottom).level == (old.node old.bottom).level) with
    | false => simp [updateVista?, valid, hr] at success
    | true => rfl
  have receivedValid : ∀ message ∈ received, message.1.valid = true ∧ 0 < message.2 ∧
      (message.1.node message.1.bottom).level = (old.node old.bottom).level := by
    intro message hm
    have h := List.all_eq_true.mp check message hm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.2, h.1.1, h.2⟩
  have identify : next = canonicalize (rawUpdate old received outdegree) := by
    rw [updateVista_defined old received outdegree valid check] at success
    exact Option.some.inj success.symm
  rw [identify]
  have properties := rawUpdate_valid_properties old received outdegree valid receivedValid
  exact canonicalize_valid_of_properties _ (rawUpdate_bottom_lt old received outdegree)
    properties.1 properties.2
theorem updateVista_total (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (valid : old.valid = true)
    (receivedValid : ∀ message ∈ received, message.1.valid = true ∧ 0 < message.2 ∧
      (message.1.node message.1.bottom).level = (old.node old.bottom).level) :
    ∃ next, updateVista? old received outdegree = some next ∧ next.valid = true ∧
      (next.node next.bottom).level = (old.node old.bottom).level + 1 := by
  have check : received.all (fun message => message.2 > 0 && message.1.valid &&
      (message.1.node message.1.bottom).level == (old.node old.bottom).level) = true := by
    apply List.all_eq_true.mpr
    intro message hm
    obtain ⟨messageValid, positive, level⟩ := receivedValid message hm
    simp only [messageValid, level, beq_self_eq_true, Bool.and_true,
      decide_eq_true_eq, positive]
  have success := updateVista_defined old received outdegree valid check
  exact ⟨_, success, updateVista_valid _ _ _ _ success, (updateVista_sound _ _ _ _ success).1⟩
@[simp] theorem initialVista_valid (leader : Bool) : (initialVista leader).valid = true := by
  apply valid_of_properties
  · simp [initialVista]
  · intro i hi
    have eq : i = 0 := by change i < 1 at hi; omega
    subst i
    simp [initialVista, nodeValid, Vista.node]
  · simp [initialVista]
  · intro i hi
    have eq : i = 0 := by change i < 1 at hi; omega
    subst i
    exact .root
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
abbrev VistaRoundInput := List (Vista × Nat) × Nat
def updateMany? (old : Vista) : List VistaRoundInput → Option Vista
  | [] => some old
  | input :: rest => (updateVista? old input.1 input.2).bind (fun next => updateMany? next rest)
def InputsAt : Nat → List VistaRoundInput → Prop
  | _, [] => True
  | depth, input :: rest =>
      (∀ message ∈ input.1, message.1.valid = true ∧ 0 < message.2 ∧
        (message.1.node message.1.bottom).level = depth) ∧ InputsAt (depth+1) rest
theorem updateMany_valid (old : Vista) (inputs : List VistaRoundInput) (next : Vista)
    (valid : old.valid = true) (success : updateMany? old inputs = some next) : next.valid = true := by
  induction inputs generalizing old with
  | nil =>
      have equal : old = next := Option.some.inj success
      exact equal ▸ valid
  | cons input rest ih =>
      cases step : updateVista? old input.1 input.2 with
      | none => simp only [updateMany?, step, Option.bind_none] at success; contradiction
      | some middle =>
          have remainder : updateMany? middle rest = some next := by
            simpa only [updateMany?, step, Option.bind_some] using success
          exact ih middle (updateVista_valid old input.1 input.2 middle step) remainder
theorem updateMany_total (old : Vista) (inputs : List VistaRoundInput)
    (valid : old.valid = true) (messages : InputsAt (old.node old.bottom).level inputs) :
    ∃ next, updateMany? old inputs = some next ∧ next.valid = true ∧
      (next.node next.bottom).level = (old.node old.bottom).level + inputs.length := by
  induction inputs generalizing old with
  | nil => exact ⟨old, rfl, valid, by simp⟩
  | cons input rest ih =>
      obtain ⟨head, tail⟩ := messages
      obtain ⟨middle, step, middleValid, level⟩ := updateVista_total old input.1 input.2 valid head
      have tailAt : InputsAt (middle.node middle.bottom).level rest := by rw [level]; exact tail
      obtain ⟨next, restSuccess, nextValid, nextLevel⟩ := ih middle middleValid tailAt
      refine ⟨next, ?_, nextValid, ?_⟩
      · simpa only [updateMany?, step, Option.bind_some] using restSuccess
      · simpa only [level, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using nextLevel
theorem initial_updateMany_total (leader : Bool) (inputs : List VistaRoundInput)
    (messages : InputsAt 0 inputs) :
    ∃ next, updateMany? (initialVista leader) inputs = some next ∧ next.valid = true ∧
      (next.node next.bottom).level = inputs.length := by
  have initialLevel : ((initialVista leader).node (initialVista leader).bottom).level = 0 := by
    simp [initialVista, Vista.node]
  have result := updateMany_total (initialVista leader) inputs (initialVista_valid leader)
    (by simpa only [initialLevel] using messages)
  simpa only [initialLevel, Nat.zero_add] using result
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open scoped BigOperators
def senderBundles {V : Type} (senders : List V) (edge : V → V → Nat)
    (states : V → Vista) (receiver : V) : List (Vista × Nat) :=
  senders.filterMap (fun sender =>
    if edge sender receiver = 0 then none else some (states sender, edge sender receiver))
noncomputable def physicalBundles {V : Type} [Fintype V] (edge : V → V → Nat)
    (states : V → Vista) (receiver : V) : List (Vista × Nat) :=
  senderBundles Finset.univ.toList edge states receiver
theorem mem_senderBundles {V : Type} (senders : List V) (edge : V → V → Nat)
    (states : V → Vista) (receiver : V) (message : Vista × Nat)
    (present : message ∈ senderBundles senders edge states receiver) :
    ∃ sender ∈ senders, 0 < edge sender receiver ∧ message = (states sender, edge sender receiver) := by
  obtain ⟨sender, member, outcome⟩ := List.mem_filterMap.mp present
  by_cases zero : edge sender receiver = 0
  · simp [zero] at outcome
  · refine ⟨sender, member, Nat.pos_of_ne_zero zero, ?_⟩
    simpa only [zero, if_false, Option.some.injEq] using outcome.symm
theorem senderBundles_histories {V : Type} (senders : List V) (edge : V → V → Nat)
    (states : V → Vista) (receiver : V) (depth : Nat) :
    receivedHistories depth (senderBundles senders edge states receiver) =
      (senders.map (fun sender => Multiset.replicate (edge sender receiver)
        (decodeNode (states sender) depth (states sender).bottom))).sum := by
  induction senders with
  | nil => rfl
  | cons sender rest ih =>
      by_cases zero : edge sender receiver = 0
      · simpa [senderBundles, receivedHistories, zero] using ih
      · simpa [senderBundles, receivedHistories, zero] using congrArg
          (fun tail => Multiset.replicate (edge sender receiver)
            (decodeNode (states sender) depth (states sender).bottom) + tail) ih
theorem physicalBundles_histories {V : Type} [Fintype V] (edge : V → V → Nat)
    (states : V → Vista) (receiver : V) (depth : Nat) :
    receivedHistories depth (physicalBundles edge states receiver) =
      Counting.incoming edge (fun sender => decodeNode (states sender) depth (states sender).bottom) receiver := by
  classical
  rw [physicalBundles, senderBundles_histories]
  rw [← List.sum_toFinset _ (Finset.nodup_toList (Finset.univ : Finset V)), Finset.toList_toFinset]
  rfl
theorem physicalBundles_valid {V : Type} [Fintype V] (edge : V → V → Nat)
    (states : V → Vista) (depth : Nat)
    (valid : ∀ sender, (states sender).valid = true)
    (levels : ∀ sender, ((states sender).node (states sender).bottom).level = depth) (receiver : V) :
    ∀ message ∈ physicalBundles edge states receiver,
      message.1.valid = true ∧ 0 < message.2 ∧
        (message.1.node message.1.bottom).level = ((states receiver).node (states receiver).bottom).level := by
  intro message present
  obtain ⟨sender, _, positive, rfl⟩ := mem_senderBundles _ _ _ _ _ present
  exact ⟨valid sender, positive, (levels sender).trans (levels receiver).symm⟩
theorem physical_vista_update {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (depth : Nat) (states : V → Vista)
    (valid : ∀ sender, (states sender).valid = true)
    (levels : ∀ sender, ((states sender).node (states sender).bottom).level = depth)
    (histories : ∀ sender, decodeNode (states sender) depth (states sender).bottom =
      Counting.history G leader depth sender) (receiver : V) :
    ∃ next, updateVista? (states receiver) (physicalBundles (G (depth + 1)) states receiver)
        (∑ sender, G (depth + 1) receiver sender) = some next ∧ next.valid = true ∧
      (next.node next.bottom).level = depth + 1 ∧
      decodeNode next (depth + 1) next.bottom = Counting.history G leader (depth + 1) receiver := by
  have messages := physicalBundles_valid (G (depth + 1)) states depth valid levels receiver
  obtain ⟨next, updated, nextValid, nextLevel⟩ := updateVista_total (states receiver)
    (physicalBundles (G (depth + 1)) states receiver) (∑ sender, G (depth + 1) receiver sender)
    (valid receiver) messages
  refine ⟨next, updated, nextValid, nextLevel.trans (congrArg (fun t => t + 1) (levels receiver)), ?_⟩
  have sound := (updateVista_sound _ _ _ _ updated).2
  have oldLevel := levels receiver
  subst depth
  rw [physicalBundles_histories] at sound
  have messageHistories : (fun sender => decodeNode (states sender)
      ((states receiver).node (states receiver).bottom).level (states sender).bottom) =
      Counting.history G leader ((states receiver).node (states receiver).bottom).level := funext histories
  rw [messageHistories] at sound
  exact sound.trans (Prod.ext (histories receiver) (Prod.ext rfl rfl))
noncomputable def physicalVistaRun {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) : Nat → V → Vista
  | 0, receiver => initialVista (leader receiver)
  | depth + 1, receiver =>
      let previous := physicalVistaRun G leader depth
      (updateVista? (previous receiver) (physicalBundles (G (depth + 1)) previous receiver)
        (∑ sender, G (depth + 1) receiver sender)).getD (previous receiver)
theorem physical_vista_run_correct {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (depth : Nat) (receiver : V) :
    (physicalVistaRun G leader depth receiver).valid = true ∧
    ((physicalVistaRun G leader depth receiver).node (physicalVistaRun G leader depth receiver).bottom).level = depth ∧
    decodeNode (physicalVistaRun G leader depth receiver) depth
      (physicalVistaRun G leader depth receiver).bottom = Counting.history G leader depth receiver := by
  induction depth generalizing receiver with
  | zero =>
      exact ⟨initialVista_valid (leader receiver), by simp [physicalVistaRun, initialVista, Vista.node], rfl⟩
  | succ depth ih =>
      have all : ∀ sender,
          (physicalVistaRun G leader depth sender).valid = true ∧
          ((physicalVistaRun G leader depth sender).node (physicalVistaRun G leader depth sender).bottom).level = depth ∧
          decodeNode (physicalVistaRun G leader depth sender) depth
            (physicalVistaRun G leader depth sender).bottom = Counting.history G leader depth sender := by
        intro sender
        exact ih sender
      obtain ⟨next, updated, valid, level, history⟩ := physical_vista_update G leader depth
        (physicalVistaRun G leader depth) (fun sender => (all sender).1)
        (fun sender => (all sender).2.1) (fun sender => (all sender).2.2) receiver
      simpa only [physicalVistaRun, updated, Option.getD_some] using And.intro valid ⟨level, history⟩
end Counting.Executable
end
section
namespace Counting.StackMachine.ProtocolBottom
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
abbrev readBottom : Routine 50 := sequence (ofProgram (ListPrograms.copyProgram 49 20 18 51))
  (sequence (discardBit 18)
    (sequence (relocate RealizabilityCheck.supplyHeader AuditPrefix.depthHeaderRoles)
      (sequence (ofProgram (ListPrograms.copyProgram 49 0 42 51))
        (sequence (ofProgram (ListPrograms.copyProgram 49 3 44 51))
          (clearRegisters AuditPrefix.depthMetadata)))))
theorem readBottom_executes (store : Store 50) (vista : Executable.Vista) (valid : vista.valid=true)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e42 : store 42=[]) (e44 : store 44=[]) (e51 : store 51=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true) :
    ∃ time≤ 10000*((store 17).length+1)^4,
      Executes readBottom store time (Function.update (Function.update store 42
        (vista.node vista.bottom).level.bits) 44 [(vista.node vista.bottom).leader]) := by
  have bottomLast:=AuditPrefix.valid_bottom_last vista valid
  have inside:=RealizabilityVerifier.bottom_inside vista valid
  let index:Fin vista.nodes.toList.length:=⟨vista.bottom,by simpa using inside⟩
  let node:=vista.node vista.bottom
  have nodeSame : vista.nodes.toList[index]=node := by
    simp [index,node,Executable.Vista.node,Array.getElem?_eq_getElem inside]
  have a:=copy_executes 49 (20:Fin 52) 18 51 (by decide) (by decide) (by decide) store e51
  rw [nodeCount,e18,List.append_nil,List.length_replicate] at a
  let copied:=Function.update store 18 (List.replicate vista.nodes.size true)
  have b:=discardBit_executes (18:Fin 52) copied
  have countTail : (copied 18).tail=List.replicate vista.bottom true := by
    simp [copied,←bottomLast,List.replicate_succ]
  rw [countTail] at b
  let indexed:=Function.update store 18 (List.replicate vista.bottom true)
  have bResult : Function.update copied 18 (List.replicate vista.bottom true)=indexed := by
    simp [copied,indexed]
  rw [bResult] at b
  let localStore:Store 28:=indexed ∘ AuditPrefix.depthHeaderRoles
  have localWork (r:Fin 30) (small:r.val<17) (different:r≠1) : localStore r=[] := by
    have diff:AuditPrefix.depthHeaderRoles r≠1 := by
      intro equal;apply different;exact Fin.ext (congrArg (fun q:Fin 52=>q.val) equal)
    have diff18:AuditPrefix.depthHeaderRoles r≠18 := by
      intro equal;have:=congrArg (fun q:Fin 52=>q.val) equal
      simp only [AuditPrefix.depthHeaderRoles,Function.Embedding.coeFn_mk] at this
      omega
    simpa [localStore,indexed,diff18] using work (AuditPrefix.depthHeaderRoles r) small diff
  obtain ⟨headerTime,headerBound,c⟩:=RealizabilityCheck.supplyHeader_executes localStore accepted tail
    (by simp [localStore,indexed,AuditPrefix.depthHeaderRoles,status]) localWork
    (by simp [localStore,indexed,AuditPrefix.depthHeaderRoles,e19]) vista.nodes.toList index suffix
    (by simp [localStore,indexed,AuditPrefix.depthHeaderRoles,source])
    (by simp [localStore,indexed,AuditPrefix.depthHeaderRoles,index])
  rw [nodeSame] at c
  let parsed:=AuditPrefix.depthParsed indexed node
  have header : Executes (relocate RealizabilityCheck.supplyHeader AuditPrefix.depthHeaderRoles) indexed headerTime parsed := by
    apply relocate_executes_frame RealizabilityCheck.supplyHeader AuditPrefix.depthHeaderRoles indexed parsed
      localStore _ headerTime rfl _ _ c
    · intro r;fin_cases r <;> simp [parsed,AuditPrefix.depthParsed,AuditPrefix.depthHeaderRoles,localStore,RealizabilityCheck.supplyHeaderStore]
    · intro r outside
      have n0:r≠0 := by intro equal;subst r;exact outside 0 rfl
      have n2:r≠2 := by intro equal;subst r;exact outside 2 rfl
      have n3:r≠3 := by intro equal;subst r;exact outside 3 rfl
      have n19:r≠19 := by intro equal;subst r;exact outside 19 rfl
      simp [parsed,AuditPrefix.depthParsed,n0,n2,n3,n19]
  have d:=copy_executes 49 (0:Fin 52) 42 51 (by decide) (by decide) (by decide) parsed
    (by simp [parsed,AuditPrefix.depthParsed,indexed,e51])
  have depth:parsed 0=node.level.bits := by simp [parsed,AuditPrefix.depthParsed]
  have vacant:parsed 42=[] := by simp [parsed,AuditPrefix.depthParsed,indexed,e42]
  rw [depth,vacant,List.append_nil] at d
  let depthSaved:=Function.update parsed 42 node.level.bits
  have copiedLeader:=copy_executes 49 (3:Fin 52) 44 51 (by decide) (by decide) (by decide) depthSaved
    (by simp [depthSaved,parsed,AuditPrefix.depthParsed,indexed,e51])
  have leaderAt:depthSaved 3=[node.leader] := by simp [depthSaved,parsed,AuditPrefix.depthParsed]
  have leaderVacant:depthSaved 44=[] := by simp [depthSaved,parsed,AuditPrefix.depthParsed,indexed,e44]
  rw [leaderAt,leaderVacant,List.append_nil,List.length_singleton] at copiedLeader
  let saved:=Function.update depthSaved 44 [node.leader]
  have nodeLength:=DagValidation.node_sequence_member_le vista.nodes.toList node
    (by rw [←nodeSame];exact List.getElem_mem index.isLt)
  have nodeBound : (Encoding.node.encode node).length≤ (store 17).length := by
    rw [source,List.length_append];omega
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  have countBound : vista.nodes.size≤ (store 17).length := by
    rw [source,List.length_append];simp only [Array.length_toList] at nodes;omega
  have metadata:=DagValidation.node_metadata_size_le node
  have suffixBound:=DagValidation.nodeSuffix_length_le node
  obtain ⟨cleanTime,cleanBound,e⟩:=DagValidation.clear_selected_executes AuditPrefix.depthMetadata saved
    (store 17).length (by
      intro r member
      simp only [AuditPrefix.depthMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl
      · change node.level.bits.length≤ _;rw [Encoding.bits_length];omega
      · change (DagValidation.parentCode node).bits.length≤ _;rw [Encoding.bits_length];omega
      · change (1:Nat)≤ _;omega
      · change (List.replicate vista.bottom true).length≤ _;rw [List.length_replicate];omega
      · change (DagValidation.nodeSuffix node).length≤ _;omega)
  have final : clearedStore AuditPrefix.depthMetadata saved=
      Function.update (Function.update store 42 node.level.bits) 44 [node.leader] := by
    funext r;fin_cases r <;> simp [clearedStore,AuditPrefix.depthMetadata,saved,depthSaved,parsed,AuditPrefix.depthParsed,indexed,work,e18,e19]
  rw [final] at e
  have tableAt : (localStore 17).length=(store 17).length := by simp [localStore,indexed,AuditPrefix.depthHeaderRoles]
  rw [tableAt] at headerBound
  let S:=(store 17).length+1
  have linear:S≤ S^4:=Nat.le_self_pow (by decide) _
  have one:1≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change cleanTime≤ 5*((store 17).length+2) at cleanBound
  refine ⟨_,?_,a.sequence (b.sequence (header.sequence (d.sequence (copiedLeader.sequence e))))⟩
  change 5*vista.nodes.size+2+1+(1+1+(headerTime+1+(5*node.level.bits.length+2+1+(7+1+cleanTime))))≤ 10000*S^4
  rw [Encoding.bits_length]
  dsimp only [S] at linear one ⊢
  omega
end Counting.StackMachine.ProtocolBottom
end
section
namespace Counting.StackMachine.DagUpdate.Raw
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def nodesRoles : Fin 17 ↪ Fin 96 := ⟨![0,71,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def readNodes : Routine 94 := sequence (mapRegisters nodesRoles DagParser.nodes.routine)
  (ofProgram (ListPrograms.reverseProgram 94 2 64))
theorem readNodes_executes (store : Store 94) (nodes : Array Executable.Node)
    (suffix : List Bool) (source : store 0=(Encoding.list Encoding.node).encode nodes.toList++suffix)
    (flag : store 71=[true]) (target : store 64=[])
    (empty : ∀ r:Fin 96,2≤ r.val → r.val≤16 → store r=[]) :
    ∃ time ≤ Complexity.polynomial DagParser.nodes.coefficient DagParser.nodes.exponent (store 0).length+
        2*((Encoding.list Encoding.node).encode nodes.toList).length+2,
      Executes readNodes store time
        (Function.update (Function.update store 0 suffix) 64 ((Encoding.list Encoding.node).encode nodes.toList)) := by
  let parser := DagParser.nodes.relabel nodesRoles
  have work (r : Fin 96) (member : r∈parser.work) : store r=[] := by
    change r∈DagParser.nodes.work.map nodesRoles at member
    obtain ⟨i,mem,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨a,b,c⟩ := DagParser.nodes.separate i mem
    fin_cases i <;> simp_all [nodesRoles]
  obtain ⟨time,bound,parsing⟩ := parser.executes store true [] flag work
  change time ≤ Complexity.polynomial DagParser.nodes.coefficient DagParser.nodes.exponent (store 0).length at bound
  change Executes (mapRegisters nodesRoles DagParser.nodes.routine) store time
    (parseStore (0:Fin 96) 71 2 store true [] (DagParser.nodes.effect (store 0))) at parsing
  rw [source,DagParser.nodes.roundtrip] at parsing
  let parsed := Function.update (Function.update store 0 suffix) 2
    ((Encoding.list Encoding.node).encode nodes.toList).reverse
  have parsedEq : parseStore (0:Fin 96) 71 2 store true []
      ⟨suffix,(Encoding.list Encoding.node).encode nodes.toList,true⟩=parsed := by
    funext r
    by_cases a:r=0 <;> by_cases b:r=71 <;> by_cases c:r=2 <;>
      simp_all [parseStore,parsed]
  rw [parsedEq] at parsing
  have reversed := reverse_executes 94 (2:Fin 96) 64 (by decide) parsed
  rw [show parsed 2=((Encoding.list Encoding.node).encode nodes.toList).reverse by simp [parsed],
    show parsed 64=[] by simp [parsed,target],List.reverse_reverse,List.append_nil,List.length_reverse] at reversed
  have final : Function.update (Function.update parsed 2 []) 64 ((Encoding.list Encoding.node).encode nodes.toList)=
      Function.update (Function.update store 0 suffix) 64 ((Encoding.list Encoding.node).encode nodes.toList) := by
    funext r
    by_cases a:r=0 <;> by_cases b:r=2 <;> by_cases c:r=64 <;> simp_all [parsed]
  rw [final] at reversed
  exact ⟨_,by omega,parsing.sequence reversed⟩
end Counting.StackMachine.DagUpdate.Raw
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.DagUpdate
def addCountStep (index count : Nat) (pending : Bool) (edge : Nat×Nat) : List (Nat×Nat)×Bool :=
  if pending then
    if index=edge.1 then ([(edge.1,edge.2+count)],false)
    else if index < edge.1 then ([(index,count),edge],false)
    else ([edge],true)
  else ([edge],false)
def addCountEntries (index count : Nat) : Bool → List (Nat×Nat) → List (Nat×Nat)
  | pending,[]=>if pending then [(index,count)] else []
  | pending,edge::rest=>
    let next:=addCountStep index count pending edge
    next.1++addCountEntries index count next.2 rest
theorem addCountEntries_inactive (index count : Nat) (edges : List (Nat×Nat)) :
    addCountEntries index count false edges=edges := by
  induction edges with
  | nil=>rfl
  | cons edge rest ih=>simp [addCountEntries,addCountStep,ih]
theorem addCountEntries_active (index count : Nat) (positive : count≠0) (edges : List (Nat×Nat)) :
    addCountEntries index count true edges=Executable.addCount index count edges := by
  induction edges with
  | nil=>simp [addCountEntries,Executable.addCount,positive]
  | cons edge rest ih=>
    rcases edge with ⟨i,c⟩
    by_cases equal : index=i
    · simp [addCountEntries,addCountStep,Executable.addCount,positive,equal,addCountEntries_inactive]
    · by_cases smaller : index < i
      · simp [addCountEntries,addCountStep,Executable.addCount,positive,equal,smaller,addCountEntries_inactive]
      · simp [addCountEntries,addCountStep,Executable.addCount,positive,equal,smaller,ih]
theorem addCountEntries_exact (index count : Nat) (edges : List (Nat×Nat)) :
    addCountEntries index count (decide (count≠0)) edges=Executable.addCount index count edges := by
  by_cases zero : count=0
  · subst count
    cases edges <;> simp [Executable.addCount,addCountEntries_inactive]
  · simpa only [zero,ne_eq,not_false_eq_true,decide_true] using addCountEntries_active index count zero edges
theorem addCountStep_length (index count : Nat) (pending : Bool) (edge : Nat×Nat) :
    (addCountStep index count pending edge).1.length ≤ 2 := by
  simp only [addCountStep]
  split
  · split
    · simp
    · split <;> simp
  · simp
end Counting.DagUpdate
end
section
namespace Counting.DagUpdate
set_option backward.isDefEq.respectTransparency false
def addCountPrefix (index count : Nat) : Bool → List (Nat×Nat) → List (Nat×Nat)×Bool
  | pending,[]=>([],pending)
  | pending,edge::rest=>
    let first:=addCountStep index count pending edge
    let tail:=addCountPrefix index count first.2 rest
    (first.1++tail.1,tail.2)
theorem addCountPrefix_flush (index count : Nat) (pending : Bool) (edges : List (Nat×Nat)) :
    (addCountPrefix index count pending edges).1++
      (if (addCountPrefix index count pending edges).2 then [(index,count)] else [])=
      addCountEntries index count pending edges := by
  induction edges generalizing pending with
  | nil=>rfl
  | cons edge rest ih=>
    simp only [addCountPrefix,addCountEntries,List.append_assoc]
    rw [ih]
theorem addCountPrefix_length (index count : Nat) (pending : Bool) (edges : List (Nat×Nat)) :
    (addCountPrefix index count pending edges).1.length ≤ 2*edges.length := by
  induction edges generalizing pending with
  | nil=>simp [addCountPrefix]
  | cons edge rest ih=>
    have head:=addCountStep_length index count pending edge
    have tail:=ih (addCountStep index count pending edge).2
    simp only [addCountPrefix,List.length_append,List.length_cons]
    omega
end Counting.DagUpdate
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem nodesValid_level_le_index (vista : Vista) (valid : NodesValid vista) (index : Nat)
    (inside : index<vista.nodes.size) : (vista.node index).level ≤ index := by
  induction index using Nat.strong_induction_on with
  | h index ih=>
    by_cases zero : (vista.node index).level=0
    · omega
    · obtain ⟨parent,_,before,level,_,_,_⟩:=nodeValid_positive vista index (valid index inside) zero
      have prior:=ih parent before (before.trans inside)
      omega
theorem maxLevelFold_le (nodes : List Node) (initial bound : Nat)
    (first : initial ≤ bound) (levels : ∀ node∈nodes,node.level ≤ bound) :
    nodes.foldl (fun n node=>max n node.level) initial ≤ bound := by
  induction nodes generalizing initial with
  | nil=>exact first
  | cons node rest ih=>
    apply ih (max initial node.level) (max_le first (levels node (by simp)))
    intro next member
    exact levels next (by simp [member])
theorem canonicalLevelCount_le_size (vista : Vista) (valid : NodesValid vista)
    (nonempty : 0<vista.nodes.size) :
    vista.nodes.foldl (fun n node=>max n node.level) 0+1 ≤ vista.nodes.size := by
  have bounded : ∀ node∈vista.nodes.toList,node.level ≤ vista.nodes.size-1 := by
    intro node member
    obtain ⟨index,inside,same⟩:=List.mem_iff_getElem.mp member
    have inArray : index<vista.nodes.size := by simpa using inside
    have level:=nodesValid_level_le_index vista valid index inArray
    have sameNode : vista.node index=node := by
      simpa [Vista.node,inArray] using same
    rw [sameNode] at level
    omega
  have maximum:=maxLevelFold_le vista.nodes.toList 0 (vista.nodes.size-1) (Nat.zero_le _) bounded
  simp only [Array.foldl_toList] at maximum
  omega
theorem canonicalLevelCount_le_size_of_valid (vista : Vista) (valid : vista.valid=true) :
    vista.nodes.foldl (fun n node=>max n node.level) 0+1 ≤ vista.nodes.size := by
  apply canonicalLevelCount_le_size vista (nodesValid_of_valid vista valid)
  simp only [Vista.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  omega
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem intern_size_le_succ (nodes : Array Node) (node : Node) :
    (intern nodes node).1.size ≤ nodes.size+1 := by
  unfold intern
  split <;> simp
theorem importFold_size_le (nodes : List Node) (state : Array Node×Array Nat) :
    (nodes.foldl (fun state node=>
      let next:=intern state.1 (referenceMap state.2 node)
      (next.1,state.2.push next.2)) state).1.size ≤ state.1.size+nodes.length := by
  induction nodes generalizing state with
  | nil=>simp
  | cons node rest ih=>
    have added:=intern_size_le_succ state.1 (referenceMap state.2 node)
    have remaining:=ih ((intern state.1 (referenceMap state.2 node)).1,
      state.2.push (intern state.1 (referenceMap state.2 node)).2)
    simp only [List.foldl_cons,List.length_cons]
    dsimp only at remaining ⊢
    omega
theorem importVista_size_le (pool : Array Node) (source : Vista) :
    (importVista pool source).1.size ≤ pool.size+source.nodes.size := by
  simpa only [importVista,←Array.foldl_toList,Array.length_toList] using
    importFold_size_le source.nodes.toList (pool,#[])
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem addCount_length_le (index count : Nat) (edges : List (Nat×Nat)) :
    (addCount index count edges).length ≤ edges.length+1 := by
  induction edges with
  | nil => simp only [addCount];split <;> simp
  | cons edge edges ih =>
    rcases edge with ⟨key,value⟩
    simp only [addCount]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · simp only [List.length_cons];omega
theorem addCount_mass (index count : Nat) (edges : List (Nat×Nat)) :
    ((addCount index count edges).map Prod.snd).sum=(edges.map Prod.snd).sum+count := by
  induction edges with
  | nil => by_cases zero : count=0 <;> simp [addCount,zero]
  | cons edge edges ih =>
    rcases edge with ⟨key,value⟩
    by_cases zero : count=0
    · simp [addCount,zero]
    · simp only [addCount,show (count==0)=false by simp [zero],Bool.false_eq_true,if_false]
      split
      · simp [Nat.add_assoc,Nat.add_comm]
      · split
        · simp [Nat.add_comm]
        · simp [ih,Nat.add_assoc]
theorem reindex_length_le (mapping : Array Nat) (source initial : List (Nat×Nat)) :
    (source.foldl (fun acc edge=>addCount (mapping[edge.1]?.getD 0) edge.2 acc) initial).length ≤
      initial.length+source.length := by
  induction source generalizing initial with
  | nil => simp
  | cons edge source ih =>
    have first:=addCount_length_le (mapping[edge.1]?.getD 0) edge.2 initial
    have tail:=ih (addCount (mapping[edge.1]?.getD 0) edge.2 initial)
    simp only [List.foldl_cons,List.length_cons]
    omega
theorem reindex_mass (mapping : Array Nat) (source initial : List (Nat×Nat)) :
    ((source.foldl (fun acc edge=>addCount (mapping[edge.1]?.getD 0) edge.2 acc) initial).map Prod.snd).sum=
      (initial.map Prod.snd).sum+(source.map Prod.snd).sum := by
  induction source generalizing initial with
  | nil => simp
  | cons edge source ih => simp only [List.foldl_cons,ih,addCount_mass,List.map_cons,List.sum_cons,Nat.add_assoc]
theorem referenceMap_incoming_length (mapping : Array Nat) (node : Node) :
    (referenceMap mapping node).incoming.length ≤ node.incoming.length := by
  simpa only [referenceMap,List.length_nil,Nat.zero_add] using reindex_length_le mapping node.incoming []
theorem referenceMap_incoming_mass (mapping : Array Nat) (node : Node) :
    ((referenceMap mapping node).incoming.map Prod.snd).sum=(node.incoming.map Prod.snd).sum := by
  simpa only [referenceMap,List.map_nil,List.sum_nil,Nat.zero_add] using reindex_mass mapping node.incoming []
private theorem nat_add_bits (a b : Nat) : (a+b).size ≤ a.size+b.size+1 := by
  apply Nat.size_le.mpr
  have first : a<2^(a.size+b.size) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have second : b<2^(a.size+b.size) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_succ]
  omega
private theorem incoming_cons_length (edge : Nat×Nat) (edges : List (Nat×Nat)) :
    (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) (edge::edges)).length=
      2*edge.1.size+1+(2*edge.2.size+1)+
        (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges).length := by
  change ((Encoding.natural.encode edge.1++Encoding.natural.encode edge.2)++
    Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges).length=_
  simp only [List.length_append,Encoding.natural_length]
theorem addCount_encoded_length (index count : Nat) (edges : List (Nat×Nat)) :
    (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) (addCount index count edges)).length ≤
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges).length+
        2*index.size+2*count.size+2 := by
  induction edges with
  | nil =>
    simp only [addCount]
    split
    · simp [Encoding.sequence]
    · rw [incoming_cons_length];simp [Encoding.sequence];omega
  | cons edge edges ih =>
    rcases edge with ⟨key,value⟩
    have sumBound:=nat_add_bits value count
    simp only [addCount]
    split
    · omega
    · split
      · simp only [incoming_cons_length];omega
      · split
        · simp only [incoming_cons_length];omega
        · simp only [incoming_cons_length];omega
theorem incoming_mass_bits (edges : List (Nat×Nat)) :
    (edges.map Prod.snd).sum.size ≤
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges).length := by
  induction edges with
  | nil => simp [Encoding.sequence]
  | cons edge edges ih =>
    have added:=nat_add_bits edge.2 (edges.map Prod.snd).sum
    simp only [List.map_cons,List.sum_cons,Encoding.sequence,List.length_append,
      Encoding.product,Encoding.natural_length] at ih ⊢
    omega
theorem incoming_length_le_bits (edges : List (Nat×Nat)) :
    edges.length ≤
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges).length := by
  induction edges with
  | nil => simp [Encoding.sequence]
  | cons edge edges ih =>
    simp only [List.length_cons,Encoding.sequence,Encoding.product,List.length_append,
      Encoding.natural_length] at ih ⊢
    omega
theorem referenceMap_count_bits (mapping : Array Nat) (node : Node)
    (edge : Nat×Nat) (member : edge∈(referenceMap mapping node).incoming) :
    edge.2.size ≤ (Encoding.node.encode node).length := by
  have term : edge.2 ≤ ((referenceMap mapping node).incoming.map Prod.snd).sum :=
    List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map.mpr ⟨edge,member,rfl⟩)
  rw [referenceMap_incoming_mass] at term
  have bits:=(Nat.size_le_size term).trans (incoming_mass_bits node.incoming)
  have sequenceLength :
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) node.incoming).length ≤
        (Encoding.node.encode node).length := by
    simp only [Encoding.node,Encoding.transport,Encoding.nodeFields,Encoding.product,
      Encoding.list,List.length_append]
    omega
  exact bits.trans sequenceLength
end Counting.Executable
end
section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def readForward : Routine 18 := sequence DagParser.wideNode.routine
  (ofProgram (ListPrograms.reverseProgram 18 2 17))
theorem readForward_executes (store : Store 18) (node : Executable.Node) (suffix : List Bool)
    (accepted : Bool) (tail : List Bool)
    (source : store 0=Encoding.node.encode node++suffix)
    (status : store 1=accepted::tail)
    (empty : ∀ r : Fin 20,2 ≤ r.val → r.val ≤ 17 → store r=[]) :
    ∃ time ≤ 2100*((store 0).length+1)^3,
      Executes readForward store time
        (Function.update (Function.update store 0 suffix) 17 (Encoding.node.encode node)) := by
  have work (r : Fin 20) (member : r∈DagParser.wideNode.work) : store r=[] := by
    change r∈DagParser.node.work.map DagParser.nodeRoles at member
    obtain ⟨small,inside,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨n0,n1,_⟩ := DagParser.node.separate small inside
    apply empty
    · have zero : small.val≠0 := by intro eq;apply n0;exact Fin.ext eq
      have one : small.val≠1 := by intro eq;apply n1;exact Fin.ext eq
      change 2 ≤ small.val
      omega
    · change small.val ≤ 17
      have := small.isLt
      omega
  obtain ⟨time,bound,ran⟩ := DagParser.wideNode.executes store accepted tail status work
  rw [source,DagParser.wideNode.roundtrip] at ran
  let parsed := Function.update (Function.update store 0 suffix) 2 (Encoding.node.encode node).reverse
  have parsedResult : parseStore 0 1 2 store accepted tail ⟨suffix,Encoding.node.encode node,true⟩=parsed := by
    funext r
    by_cases r0 : r=0 <;> by_cases r1 : r=1 <;> by_cases r2 : r=2 <;>
      simp_all [parseStore,parsed]
  rw [parsedResult] at ran
  have reversed := reverse_executes 18 (2:Fin 20) 17 (by decide) parsed
  have codeAt : parsed 2=(Encoding.node.encode node).reverse := by simp [parsed]
  have outputAt : parsed 17=[] := by simp [parsed,empty]
  rw [codeAt,outputAt,List.length_reverse,List.reverse_reverse,List.append_nil] at reversed
  have final : Function.update (Function.update parsed 2 []) 17 (Encoding.node.encode node)=
      Function.update (Function.update store 0 suffix) 17 (Encoding.node.encode node) := by
    funext r
    by_cases r0 : r=0 <;> by_cases r2 : r=2 <;> by_cases r17 : r=17 <;>
      simp [parsed,r0,r2,r17,empty]
  rw [final] at reversed
  refine ⟨time+1+(2*(Encoding.node.encode node).length+1),?_,ran.sequence reversed⟩
  change time ≤ 2029*((store 0).length+1)^3 at bound
  have codeLength : (Encoding.node.encode node).length ≤ (store 0).length := by
    rw [source,List.length_append]
    omega
  have linear : (store 0).length+1 ≤ ((store 0).length+1)^3 := Nat.le_self_pow (by decide) _
  omega
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.Executable
set_option backward.isDefEq.respectTransparency false
def firstIndex (node : Node) : List Node → Option Nat
  | [] => none
  | head::tail => if head==node then some 0 else (firstIndex node tail).map (·+1)
theorem firstIndex_findIdx (node : Node) (nodes : List Node) :
    firstIndex node nodes=nodes.findIdx? (·==node) := by
  induction nodes with
  | nil => rfl
  | cons head tail ih => simp only [firstIndex,List.findIdx?_cons,ih]
theorem firstIndex_range (node : Node) (nodes : List Node) :
    (List.range nodes.length).find? (fun i=>nodes[i]?.getD default==node)=firstIndex node nodes := by
  induction nodes with
  | nil => rfl
  | cons head tail ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.find?_cons]
    simp only [List.getElem?_cons_zero,Option.getD_some,firstIndex]
    rw [List.find?_map]
    have predicate : (fun i=>(head::tail)[i]?.getD default==node) ∘ Nat.succ=
        fun i=>tail[i]?.getD default==node := by
      funext i
      rfl
    rw [predicate,ih]
    cases head==node <;> rfl
theorem firstIndex_some_iff (node : Node) (nodes : List Node) (index : Nat) :
    firstIndex node nodes=some index ↔
      ∃ inside : index<nodes.length, nodes[index]=node ∧
        ∀ (earlierIndex : Nat) (earlier : earlierIndex < index),
          nodes[earlierIndex]'(Nat.lt_trans earlier inside)≠node := by
  rw [firstIndex_findIdx,List.findIdx?_eq_some_iff_getElem]
  simp only [beq_iff_eq]
theorem intern_firstIndex (nodes : Array Node) (node : Node) :
    intern nodes node=match firstIndex node nodes.toList with
      | some index => (nodes,index)
      | none => (nodes.push node,nodes.size) := by
  have search : (List.range nodes.size).find? (fun i=>nodes[i]?.getD default==node)=
      firstIndex node nodes.toList := by
    simpa only [Array.length_toList,Array.getElem?_toList] using firstIndex_range node nodes.toList
  simp only [intern,search]
  rfl
theorem intern_toArray (nodes : List Node) (node : Node) :
    intern nodes.toArray node=match firstIndex node nodes with
      | some index => (nodes.toArray,index)
      | none => ((nodes++[node]).toArray,nodes.length) := by
  rw [intern_firstIndex]
  simp only [List.size_toArray,List.push_toArray]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem valid_node_level_le_bottom (vista : Vista) (valid : vista.valid = true) :
    AllNodes (fun node => node.level ≤ (vista.node vista.bottom).level) vista.nodes := by
  apply (allNodes_iff (fun node => node.level ≤ (vista.node vista.bottom).level) vista).mpr
  apply valid_nodes_induction vista valid (fun i => (vista.node i).level ≤ (vista.node vista.bottom).level)
  · exact le_rfl
  · intro i hi bound p parent
    rcases nodeReady_of_check vista i hi (nodesValid_of_valid vista valid i hi) with
      ⟨_, absent, _, _⟩ | ⟨_, q, eq, _, level, _⟩
    · rw [absent] at parent
      contradiction
    · have same : q = p := Option.some.inj (eq.symm.trans parent)
      subst q
      omega
  · intro i hi bound edge present
    rcases nodeReady_of_check vista i hi (nodesValid_of_valid vista valid i hi) with
      ⟨_, _, _, absent⟩ | ⟨_, _, _, _, _, _, _, incoming⟩
    · rw [absent] at present
      contradiction
    · have level := (incoming edge present).2
      omega
theorem mergeMessages_nodup (state : MergeState) (received : List (Vista × Nat))
    (distinct : state.1.toList.Nodup) :
    (received.foldl mergeMessage state).1.toList.Nodup := by
  induction received generalizing state with
  | nil => exact distinct
  | cons message rest ih =>
      exact ih (mergeMessage state message) (importVista_nodup state.1 message.1 distinct)
theorem mergeMessages_levels (depth : Nat) (state : MergeState) (received : List (Vista × Nat))
    (bounded : AllNodes (fun node => node.level ≤ depth) state.1)
    (messages : ∀ message ∈ received,
      AllNodes (fun node => node.level ≤ depth) message.1.nodes) :
    AllNodes (fun node => node.level ≤ depth) (received.foldl mergeMessage state).1 := by
  induction received generalizing state with
  | nil => exact bounded
  | cons message rest ih =>
      exact ih (mergeMessage state message)
        (importVista_allNodes (fun node => node.level ≤ depth) (fun _ _ h => h)
          state.1 message.1 bounded (messages message (by simp)))
        (fun m hm => messages m (by simp [hm]))
theorem rawUpdate_nodup (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (valid : old.valid = true)
    (receivedValid : ∀ message ∈ received, message.1.valid = true ∧
      (message.1.node message.1.bottom).level = (old.node old.bottom).level) :
    (rawUpdate old received outdegree).nodes.toList.Nodup := by
  let depth := (old.node old.bottom).level
  let start := importVista #[] old
  let merged := received.foldl mergeMessage (start.1, [])
  let node : Node := ⟨depth+1, some (start.2[old.bottom]?.getD 0),
    (old.node old.bottom).leader, outdegree, merged.2⟩
  have distinct : merged.1.toList.Nodup :=
    mergeMessages_nodup (start.1, []) received (importVista_nodup #[] old (by simp))
  have initial : AllNodes (fun node => node.level ≤ depth) start.1 :=
    importVista_allNodes (fun node => node.level ≤ depth) (fun _ _ h => h) #[] old
      (by intro n hn; simp at hn) (valid_node_level_le_bottom old valid)
  have bounded : AllNodes (fun node => node.level ≤ depth) merged.1 :=
    mergeMessages_levels depth (start.1, []) received initial (by
      intro message member
      obtain ⟨messageValid, level⟩ := receivedValid message member
      simpa only [level] using valid_node_level_le_bottom message.1 messageValid)
  change (merged.1.push node).toList.Nodup
  rw [Array.toList_push, List.nodup_append]
  refine ⟨distinct, by simp, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst y
  intro same
  subst x
  have impossible := bounded node hx
  change depth+1 ≤ depth at impossible
  omega
theorem rawUpdate_valid (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (valid : old.valid = true)
    (receivedValid : ∀ message ∈ received, message.1.valid = true ∧ 0 < message.2 ∧
      (message.1.node message.1.bottom).level = (old.node old.bottom).level) :
    (rawUpdate old received outdegree).valid = true := by
  obtain ⟨nodes, reachable⟩ := rawUpdate_valid_properties old received outdegree valid receivedValid
  exact valid_of_properties _ (rawUpdate_bottom_lt old received outdegree) nodes
    (rawUpdate_nodup old received outdegree valid
      (fun m hm => ⟨(receivedValid m hm).1, (receivedValid m hm).2.2⟩)) reachable
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem referenceMap_identity (mapping : Array Nat) (node : Node)
    (parentIdentity : ∀ p, node.parent = some p → mapping[p]?.getD 0 = p)
    (incomingIdentity : ∀ edge ∈ node.incoming, mapping[edge.1]?.getD 0 = edge.1)
    (sorted : countsSorted node.incoming = true) : referenceMap mapping node = node := by
  refine node_eq_of_fields (referenceMap mapping node) node rfl ?_ rfl rfl ?_
  · change node.parent.map (fun i => mapping[i]?.getD 0) = node.parent
    cases h : node.parent with
    | none => rfl
    | some p => simp only [Option.map_some, parentIdentity p h]
  · apply bundleMessages_eq_implies_bundles_eq (fun i : Nat => i)
      _ _ (sparse_of_countsSorted _ (referenceMap_countsSorted mapping node))
      (sparse_of_countsSorted _ sorted) (by intros; assumption)
    rw [bundleMessages_referenceMap]
    exact bundleMessages_congr _ _ _ incomingIdentity
theorem referenceMap_range (nodes : Array Node) (node : Node) (bottom : Nat)
    (ready : NodeReady ⟨nodes, bottom⟩ node) :
    referenceMap (List.range nodes.size).toArray node = node := by
  apply referenceMap_identity
  · intro p hp
    rcases ready with ⟨_, absent, _, _⟩ | ⟨_, q, same, inside, _⟩
    · rw [absent] at hp
      contradiction
    · have equal : p = q := Option.some.inj (hp.symm.trans same)
      subst q
      simp [inside]
  · intro edge member
    rcases ready with ⟨_, _, _, absent⟩ | ⟨_, _, _, _, _, _, _, incoming⟩
    · rw [absent] at member
      contradiction
    · simp [(incoming edge member).1]
  · rcases ready with ⟨_, _, _, absent⟩ | ⟨_, _, _, _, _, _, sorted, _⟩
    · simp [absent, countsSorted]
    · exact sorted
theorem intern_fresh (nodes : Array Node) (node : Node) (absent : node ∉ nodes.toList) :
    intern nodes node = (nodes.push node, nodes.size) := by
  have empty : (List.range nodes.size).find? (fun i => nodes[i]?.getD default == node) = none := by
    apply List.find?_eq_none.mpr
    intro i member
    have inside := List.mem_range.mp member
    have neq : nodes[i] ≠ node := by
      intro same
      exact absent (same ▸ (Array.mem_toList_iff.mpr (Array.getElem_mem inside)))
    simp [Array.getElem?_eq_getElem inside, neq]
  simp only [intern, empty]
theorem importVista_empty_identity_of_nodes (source : Vista)
    (valid : NodesValid source) (distinct : source.nodes.toList.Nodup) :
    importVista #[] source = (source.nodes, (List.range source.nodes.size).toArray) := by
  rcases source with ⟨⟨nodes⟩, bottom⟩
  induction nodes using List.reverseRecOn with
  | nil => rfl
  | append_singleton nodes node ih =>
      let previous : Vista := ⟨⟨nodes⟩, bottom⟩
      have pushed : (⟨nodes ++ [node]⟩ : Array Node) = previous.nodes.push node := by
        apply Array.ext'
        simp [previous]
      rw [pushed] at valid distinct ⊢
      obtain ⟨oldValid, ready⟩ := nodesValid_of_push _ _ _ valid
      have oldDistinct : previous.nodes.toList.Nodup := by
        rw [Array.toList_push, List.nodup_append] at distinct
        exact distinct.1
      have absent : node ∉ previous.nodes.toList := by
        rw [Array.toList_push, List.nodup_append] at distinct
        intro member
        exact distinct.2.2 node member node (by simp) rfl
      rw [importVista_push, ih oldValid oldDistinct]
      change ((intern previous.nodes (referenceMap (List.range previous.nodes.size).toArray node)).1,
        (List.range previous.nodes.size).toArray.push
          (intern previous.nodes (referenceMap (List.range previous.nodes.size).toArray node)).2) = _
      rw [referenceMap_range previous.nodes node bottom ready, intern_fresh _ _ absent]
      congr 1
      apply Array.ext'
      simp [List.range_succ]
theorem importVista_empty_identity (source : Vista) (valid : source.valid = true) :
    importVista #[] source = (source.nodes, (List.range source.nodes.size).toArray) :=
  importVista_empty_identity_of_nodes source (nodesValid_of_valid source valid)
    (nodes_nodup_of_valid source valid)
theorem rawUpdate_starting_old (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (valid : old.valid = true) :
    rawUpdate old received outdegree =
      let merged := received.foldl mergeMessage (old.nodes, [])
      ⟨merged.1.push ⟨(old.node old.bottom).level+1, some old.bottom,
        (old.node old.bottom).leader, outdegree, merged.2⟩, merged.1.size⟩ := by
  have inside : old.bottom < old.nodes.size := by
    simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  simp [rawUpdate, importVista_empty_identity old valid, inside]
theorem rawUpdate_starting_old_intern (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (valid : old.valid = true)
    (receivedValid : ∀ message ∈ received, message.1.valid = true ∧
      (message.1.node message.1.bottom).level = (old.node old.bottom).level) :
    let merged := received.foldl mergeMessage (old.nodes, [])
    let node : Node := ⟨(old.node old.bottom).level+1, some old.bottom,
      (old.node old.bottom).leader, outdegree, merged.2⟩
    intern merged.1 node = (merged.1.push node, merged.1.size) := by
  let merged := received.foldl mergeMessage (old.nodes, [])
  let node : Node := ⟨(old.node old.bottom).level+1, some old.bottom,
    (old.node old.bottom).leader, outdegree, merged.2⟩
  have distinct := rawUpdate_nodup old received outdegree valid receivedValid
  rw [rawUpdate_starting_old old received outdegree valid] at distinct
  change (merged.1.push node).toList.Nodup at distinct
  apply intern_fresh
  intro member
  rw [Array.toList_push, List.nodup_append] at distinct
  exact distinct.2.2 node member node (by simp) rfl
end Counting.Executable
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev Record := Nat×Executable.Node
def recordCodec : Encoding.Codec Record := Encoding.product Encoding.natural Encoding.node
def recordParser : VerifiedParser 15 0 1 2 Record recordCodec :=
  DagParser.natural.product (by decide) (by decide) (by decide) DagParser.node
def wideRecord : VerifiedParser 18 0 1 2 Record recordCodec := recordParser.relabel DagParser.nodeRoles
def readRecord : Routine 18 := sequence wideRecord.routine (ofProgram (ListPrograms.reverseProgram 18 2 17))
theorem readRecord_executes (store : Store 18) (record : Record) (suffix : List Bool)
    (accepted : Bool) (tail : List Bool)
    (source : store 0=recordCodec.encode record++suffix) (status : store 1=accepted::tail)
    (empty : ∀ r : Fin 20,2≤ r.val → r.val≤17 → store r=[]) :
    ∃ time≤2100*((store 0).length+1)^3,
      Executes readRecord store time
        (Function.update (Function.update store 0 suffix) 17 (recordCodec.encode record)) := by
  have work (r : Fin 20) (member : r∈wideRecord.work) : store r=[] := by
    change r∈recordParser.work.map DagParser.nodeRoles at member
    obtain ⟨small,inside,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨n0,n1,_⟩ := recordParser.separate small inside
    apply empty
    · have zero : small.val≠0 := by intro equal;apply n0;exact Fin.ext equal
      have one : small.val≠1 := by intro equal;apply n1;exact Fin.ext equal
      change 2 ≤ small.val
      omega
    · change small.val≤17
      have := small.isLt
      omega
  obtain ⟨time,bound,ran⟩ := wideRecord.executes store accepted tail status work
  rw [source,wideRecord.roundtrip] at ran
  let parsed := Function.update (Function.update store 0 suffix) 2 (recordCodec.encode record).reverse
  have parsedResult : parseStore 0 1 2 store accepted tail ⟨suffix,recordCodec.encode record,true⟩=parsed := by
    funext r
    by_cases r0 : r=0 <;> by_cases r1 : r=1 <;> by_cases r2 : r=2 <;>
      simp_all [parseStore,parsed]
  rw [parsedResult] at ran
  have reversed := reverse_executes 18 (2:Fin 20) 17 (by decide) parsed
  have codeAt : parsed 2=(recordCodec.encode record).reverse := by simp [parsed]
  have outputAt : parsed 17=[] := by simp [parsed,empty]
  rw [codeAt,outputAt,List.length_reverse,List.reverse_reverse,List.append_nil] at reversed
  have final : Function.update (Function.update parsed 2 []) 17 (recordCodec.encode record)=
      Function.update (Function.update store 0 suffix) 17 (recordCodec.encode record) := by
    funext r
    by_cases r0 : r=0 <;> by_cases r2 : r=2 <;> by_cases r17 : r=17 <;>
      simp [parsed,r0,r2,r17,empty]
  rw [final] at reversed
  refine ⟨time+1+(2*(recordCodec.encode record).length+1),?_,ran.sequence reversed⟩
  change time≤2070*((store 0).length+1)^3 at bound
  have size : (recordCodec.encode record).length≤(store 0).length := by rw [source,List.length_append];omega
  have linear : (store 0).length+1≤((store 0).length+1)^3 := Nat.le_self_pow (by decide) _
  omega
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def collectIndexRoles : PowerWorkspace 91 := ⟨![83,3,2,4,5],by decide⟩
def emitSelected : Routine 94 := sequence (emitNatural 91 collectIndexRoles)
  (sequence (move 93 3 85 4) (pushBit 86 true))
def selectedRecordStore (store : Store 94) (index : Nat) (node : Executable.Node) : Store 94 :=
  Function.update (Function.update (Function.update store 3 [])
    85 (Sort.recordCodec.encode (index,node)++store 85)) 86 (true::store 86)
theorem emitSelected_executes (store : Store 94) (index : Nat) (node : Executable.Node)
    (source : store 3=Encoding.node.encode node) (indexAt : store 83=List.replicate index true)
    (e2 : store 2=[]) (e4 : store 4=[]) (e5 : store 5=[]) :
    ∃ time ≤ 100*(index+(Encoding.node.encode node).length+1)^2,
      Executes emitSelected store time (selectedRecordStore store index node) := by
  obtain ⟨time,bound,emit⟩ := emitNatural_executes 91 collectIndexRoles store e2 e4 e5
  change time≤20*((store 83).length+1)^2 at bound
  change Executes (emitNatural 91 collectIndexRoles) store time
    (Function.update store 3 (Encoding.natural.encode (store 83).length++store 3)) at emit
  rw [indexAt,List.length_replicate,source] at emit
  rw [indexAt,List.length_replicate] at bound
  let a := Function.update store 3 (Sort.recordCodec.encode (index,node))
  have move := move_executes 93 (3:Fin 96) 85 4 (by decide) (by decide) (by decide) a (by simp [a,e4])
  rw [show a 3=Sort.recordCodec.encode (index,node) by simp [a],show a 85=store 85 by simp [a]] at move
  let b := Function.update (Function.update a 85 (Sort.recordCodec.encode (index,node)++store 85)) 3 []
  have push := pushBit_executes (86:Fin 96) true b
  have final : Function.update b 86 (true::b 86)=selectedRecordStore store index node := by
    funext r
    by_cases r3:r=3 <;> by_cases r85:r=85 <;> by_cases r86:r=86 <;>
      simp [selectedRecordStore,b,a,r3,r85,r86]
  rw [final] at push
  refine ⟨_,?_,emit.sequence (move.sequence push)⟩
  have size : index.size ≤ index := Nat.size_le.mpr Nat.lt_two_pow_self
  have length : (Sort.recordCodec.encode (index,node)).length=2*index.size+1+(Encoding.node.encode node).length := by
    simp only [Sort.recordCodec,Encoding.product,List.length_append,Encoding.natural_length]
  rw [length]
  nlinarith
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def chooseRecord : Routine 94 := branchRoutine 67 emitSelected (clear 3)
def chosenRecordStore (store : Store 94) (index : Nat) (node : Executable.Node) (selected : Bool) : Store 94 :=
  if selected then selectedRecordStore (Function.update store 67 []) index node
  else Function.update (Function.update store 67 []) 3 []
theorem chooseRecord_executes (store : Store 94) (index : Nat) (node : Executable.Node) (selected : Bool)
    (source : store 3=Encoding.node.encode node) (indexAt : store 83=List.replicate index true)
    (flag : store 67=[selected]) (e2 : store 2=[]) (e4 : store 4=[]) (e5 : store 5=[]) :
    ∃ time ≤ 101*(index+(Encoding.node.encode node).length+1)^2,
      Executes chooseRecord store time (chosenRecordStore store index node selected) := by
  let ready := Function.update store 67 []
  cases selected with
  | false =>
    have clear := clear_executes (3:Fin 96) ready
    rw [show ready 3=Encoding.node.encode node by simp [ready,source]] at clear
    have run := branch_executes_false (67:Fin 96) emitSelected (Routine.clear 3) store
      (Function.update ready 3 []) [] ((Encoding.node.encode node).length+1) flag clear
    refine ⟨_,?_,run⟩
    have linear : index+(Encoding.node.encode node).length+1≤
        (index+(Encoding.node.encode node).length+1)^2 := Nat.le_self_pow (by decide) _
    omega
  | true =>
    obtain ⟨time,bound,emit⟩ := emitSelected_executes ready index node
      (by simp [ready,source]) (by simp [ready,indexAt]) (by simp [ready,e2])
      (by simp [ready,e4]) (by simp [ready,e5])
    have run := branch_executes_true (67:Fin 96) emitSelected (clear 3) store
      (selectedRecordStore ready index node) [] time flag emit
    refine ⟨_,?_,run⟩
    have positive : 1≤(index+(Encoding.node.encode node).length+1)^2 := Nat.one_le_pow' _ _
    omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem lexLE_true_iff_not_reverse (left right : List Nat) :
    lexLE left right=true ↔ ¬List.Lex (·<·) right left := by
  induction left generalizing right with
  | nil => simp [lexLE]
  | cons a left ih =>
    cases right with
    | nil => simp [lexLE]
    | cons b right =>
      by_cases same : a=b
      · subst b
        simpa [lexLE,List.cons_lex_cons_iff] using ih right
      · simp only [lexLE,beq_iff_eq,same,if_false,decide_eq_true_eq,
          List.cons_lex_cons_iff,Ne.symm same,false_and,or_false]
        omega
theorem lexLE_true_iff_le (left right : List Nat) :
    lexLE left right=true ↔ left≤ right := by
  rw [lexLE_true_iff_not_reverse]
  change ¬right<left ↔ left≤ right
  exact not_lt
theorem lexLE_refl (value : List Nat) : lexLE value value=true :=
  (lexLE_true_iff_le _ _).mpr le_rfl
theorem lexLE_trans {first second third : List Nat}
    (before : lexLE first second=true) (after : lexLE second third=true) :
    lexLE first third=true :=
  (lexLE_true_iff_le _ _).mpr (le_trans ((lexLE_true_iff_le _ _).mp before)
    ((lexLE_true_iff_le _ _).mp after))
theorem lexLE_total (first second : List Nat) : lexLE first second=true ∨ lexLE second first=true :=
  (le_total first second).imp ((lexLE_true_iff_le _ _).mpr) ((lexLE_true_iff_le _ _).mpr)
theorem lexLE_antisymm {first second : List Nat}
    (before : lexLE first second=true) (after : lexLE second first=true) : first=second :=
  le_antisymm ((lexLE_true_iff_le _ _).mp before) ((lexLE_true_iff_le _ _).mp after)
private theorem flatten_pairs_injective :
    Function.Injective (fun values : List (Nat×Nat)=>values.flatMap (fun edge=>[edge.1,edge.2])) := by
  intro first second equal
  induction first generalizing second with
  | nil =>
    cases second with
    | nil => rfl
    | cons pair rest => simp at equal
  | cons pair rest ih =>
    cases second with
    | nil => simp at equal
    | cons other tail =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at equal
      have pairEqual : pair=other := Prod.ext equal.1 equal.2.1
      exact congrArg₂ List.cons pairEqual (ih equal.2.2)
private theorem parentNumber_injective :
    Function.Injective (fun parent : Option Nat=>(parent.map (·+1)).getD 0) := by
  intro first second equal
  cases first <;> cases second <;> simp_all
theorem Node.key_injective : Function.Injective Node.key := by
  intro first second equal
  rcases first with ⟨level,parent,leader,degree,incoming⟩
  rcases second with ⟨level',parent',leader',degree',incoming'⟩
  simp only [Node.key,List.cons_append,List.nil_append,List.cons.injEq] at equal
  obtain ⟨levels,leaders,parents,degrees,edges⟩ := equal
  have parentEqual := parentNumber_injective parents
  have leaderEqual : leader=leader' := by cases leader <;> cases leader' <;> simp_all
  have edgeEqual := flatten_pairs_injective edges
  subst level'
  subst parent'
  subst leader'
  subst degree'
  subst incoming'
  rfl
theorem Node.key_antisymm {first second : Node}
    (before : lexLE first.key second.key=true) (after : lexLE second.key first.key=true) : first=second :=
  Node.key_injective (lexLE_antisymm before after)
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem Node.mergeSort_eq_insertionSort (nodes : List Node) :
    nodes.mergeSort (fun a b=>lexLE a.key b.key)=
      nodes.insertionSort (fun a b=>lexLE a.key b.key=true) := by
  let relation : Node→Node→Prop := fun a b=>lexLE a.key b.key=true
  letI : DecidableRel relation := fun _ _=>inferInstance
  letI : Std.Total relation := ⟨fun a b=>lexLE_total a.key b.key⟩
  letI : IsTrans Node relation := ⟨fun _ _ _ first second=>lexLE_trans first second⟩
  letI : Std.Antisymm relation := ⟨fun _ _ first second=>Node.key_antisymm first second⟩
  simpa only [relation,Bool.decide_eq_true] using List.mergeSort_eq_insertionSort relation nodes
theorem referenceMap_sorted_nodes (vista : Vista) (mapping : Array Nat) (indices : List Nat) :
    (indices.mergeSort (fun i j=>lexLE (referenceMap mapping (vista.node i)).key
        (referenceMap mapping (vista.node j)).key)).map (fun i=>referenceMap mapping (vista.node i))=
      (indices.map (fun i=>referenceMap mapping (vista.node i))).insertionSort
        (fun a b=>lexLE a.key b.key=true) := by
  rw [List.map_mergeSort (s:=fun a b : Node=>lexLE a.key b.key) (fun _ _ _ _=>rfl)]
  exact Node.mergeSort_eq_insertionSort _
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
private theorem orderedInsert_skip {α : Type*} (rel : α→α→Prop) [DecidableRel rel]
    (value : α) (before after : List α) (skipped : ∀ item∈before,¬rel value item) :
    List.orderedInsert rel value (before++after)=before++List.orderedInsert rel value after := by
  induction before with
  | nil => rfl
  | cons head tail ih =>
    have no := skipped head (by simp)
    simp only [List.cons_append,List.orderedInsert_cons,if_neg no]
    rw [ih (fun item member=>skipped item (by simp [member]))]
theorem mergeSort_eq_stableInsertion {α : Type*} (compare : α→α→Bool)
    (trans : ∀ a b c,compare a b=true → compare b c=true → compare a c=true)
    (total : ∀ a b,compare a b=true ∨ compare b a=true) (values : List α) :
    values.mergeSort compare=values.insertionSort (fun a b=>compare a b=true) := by
  have totalBool : ∀ a b,compare a b || compare b a := by
    intro a b
    simpa only [Bool.or_eq_true] using total a b
  induction values with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨before,after,whole,rest,skipped⟩ := List.mergeSort_cons trans totalBool head tail
    have sorted := List.pairwise_mergeSort trans totalBool (head::tail)
    rw [whole,List.pairwise_append] at sorted
    have follows := (List.pairwise_cons.mp sorted.2.1).1
    rw [whole,List.insertionSort_cons,←ih,rest,orderedInsert_skip]
    · congr 1
      cases after with
      | nil => rfl
      | cons first remaining =>
        exact (List.orderedInsert_cons_of_le (fun a b=>compare a b=true) remaining (follows first (by simp))).symm
    · intro item member equal
      have no := skipped item member
      simp [equal] at no
theorem canonical_ordered_indices (vista : Vista) (mapping : Array Nat) (indices : List Nat) :
    indices.mergeSort (fun i j=>lexLE (referenceMap mapping (vista.node i)).key
      (referenceMap mapping (vista.node j)).key)=
    indices.insertionSort (fun i j=>lexLE (referenceMap mapping (vista.node i)).key
      (referenceMap mapping (vista.node j)).key=true) := by
  apply mergeSort_eq_stableInsertion
  · intro a b c first second
    exact lexLE_trans first second
  · intro a b
    exact lexLE_total _ _
theorem canonical_ordered_indices_fold (vista : Vista) (mapping : Array Nat) (indices : List Nat) :
    indices.mergeSort (fun i j=>lexLE (referenceMap mapping (vista.node i)).key
      (referenceMap mapping (vista.node j)).key)=
    indices.reverse.foldl (fun sorted index=>List.orderedInsert
      (fun i j=>lexLE (referenceMap mapping (vista.node i)).key
        (referenceMap mapping (vista.node j)).key=true) index sorted) [] := by
  rw [canonical_ordered_indices,List.insertionSort,List.foldr_eq_foldl_reverse]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Sort
def recordLE (query current : Record) : Bool := Executable.lexLE query.2.key current.2.key
def scanRecords (query : Record) (inserted : Bool) : List Record → List Record×Bool
  | [] => ([],inserted)
  | current::rest =>
    let before := recordLE query current
    let next := scanRecords query (inserted || before) rest
    ((if !inserted && before then [query,current] else [current])++next.1,next.2)
def completedRecords (query : Record) (inserted : Bool) (records : List Record) : List Record :=
  (scanRecords query inserted records).1++
    (if (scanRecords query inserted records).2 then [] else [query])
theorem scanRecords_inserted (query : Record) (records : List Record) :
    scanRecords query true records=(records,true) := by
  induction records with
  | nil => rfl
  | cons current rest ih => simp [scanRecords,ih]
theorem completedRecords_inserted (query : Record) (records : List Record) :
    completedRecords query true records=records := by
  simp [completedRecords,scanRecords_inserted]
theorem completedRecords_orderedInsert (query : Record) (records : List Record) :
    completedRecords query false records=List.orderedInsert (fun a b=>recordLE a b=true) query records := by
  induction records with
  | nil => rfl
  | cons current rest ih =>
    cases before : recordLE query current with
    | false =>
      simpa [completedRecords,scanRecords,before,List.orderedInsert_cons] using congrArg (List.cons current) ih
    | true => simp [completedRecords,scanRecords,before,scanRecords_inserted,List.orderedInsert_cons]
theorem scanRecords_length_le (query : Record) (inserted : Bool) (records : List Record) :
    (scanRecords query inserted records).1.length≤ records.length+1 := by
  cases inserted with
  | true => simp [scanRecords_inserted]
  | false =>
    have finished := List.orderedInsert_length (fun a b=>recordLE a b=true) records query
    rw [←completedRecords_orderedInsert,completedRecords,List.length_append] at finished
    omega
end Counting.StackMachine.DagUpdate.Sort
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Sort
theorem recordLE_trans {a b c : Record} (first : recordLE a b=true) (second : recordLE b c=true) :
    recordLE a c=true := Executable.lexLE_trans first second
theorem recordLE_total (a b : Record) : recordLE a b=true ∨ recordLE b a=true :=
  Executable.lexLE_total _ _
def indexedSignatures (vista : Executable.Vista) (mapping : Array Nat) (indices : List Nat) : List Record :=
  indices.map (fun index=>(index,Executable.referenceMap mapping (vista.node index)))
theorem indexedSignatures_sorted (vista : Executable.Vista) (mapping : Array Nat) (indices : List Nat) :
    (indexedSignatures vista mapping indices).insertionSort (fun a b=>recordLE a b=true)=
      indexedSignatures vista mapping (indices.mergeSort (fun i j=>
        Executable.lexLE (Executable.referenceMap mapping (vista.node i)).key
          (Executable.referenceMap mapping (vista.node j)).key)) := by
  rw [←Executable.mergeSort_eq_stableInsertion recordLE
    (fun _ _ _ first second=>recordLE_trans first second) recordLE_total]
  exact (List.map_mergeSort (s:=recordLE) (fun _ _ _ _=>rfl)).symm
theorem indexedSignatures_sorted_fold (vista : Executable.Vista) (mapping : Array Nat) (indices : List Nat) :
    (indexedSignatures vista mapping indices).reverse.foldl
      (fun sorted current=>List.orderedInsert (fun a b=>recordLE a b=true) current sorted) []=
      indexedSignatures vista mapping (indices.mergeSort (fun i j=>
        Executable.lexLE (Executable.referenceMap mapping (vista.node i)).key
          (Executable.referenceMap mapping (vista.node j)).key)) := by
  rw [List.foldl_reverse]
  exact indexedSignatures_sorted vista mapping indices
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.Lookup
set_option backward.isDefEq.respectTransparency false
def headProgram (extra : Nat) (source output status : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 5
  code control := match control.val with
    | 0 => .pop source 3 1 2
    | 1 => .push output false 4
    | 2 => .push output true 4
    | 3 => .push status false 5
    | 4 => .push status true 5
    | _ => .halt
def headCost (input : List Bool) : Nat := if input=[] then 2 else 3
theorem headCost_le (input : List Bool) : headCost input ≤ 3 := by
  unfold headCost
  split_ifs <;> omega
theorem head_executes (extra : Nat) (source output status : Fin (extra+2))
    (so : source ≠ output) (sf : source ≠ status) (of : output ≠ status)
    (store : Fin (extra+2) → List Bool) :
    Routine.Executes (Routine.ofProgram (headProgram extra source output status)) store
      (headCost (store source))
      (Function.update (Function.update (Function.update store source (store source).tail)
        output ((store source).head?.toList++store output))
        status ((store source).head?.isSome::store status)) := by
  refine ⟨⟨5,_⟩,?_,rfl,rfl⟩
  cases input : store source with
  | nil =>
      simp +instances [headCost,input,Machine.run,step,headProgram]
      funext r
      cases h : instDecidableEqFin (extra+2) r status <;> simp_all [Function.update]
      split_ifs <;> simp_all
  | cons bit rest =>
      cases bit <;>
        simp +instances [headCost,input,Machine.run,step,headProgram,Ne.symm so,Ne.symm sf,Ne.symm of]
      all_goals
        funext r
        cases h : instDecidableEqFin (extra+2) r status <;> simp_all [Function.update]
end Counting.StackMachine.Lookup
end


