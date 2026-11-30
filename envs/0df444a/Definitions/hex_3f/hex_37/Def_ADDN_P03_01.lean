-- Prove2me | Definitions.hex_3f.hex_37.Def_ADDN_P03_01
-- name    : ADDN_P03_01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:12:28.179113+00:00
-- url     : https://prove2.me/theorems/3f37c50e-69c5-59db-b4a3-b5edc5231679
-- title:
--   ADDN library part P03-1
-- statement:
--   Part 1 of segment `P03` of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.DagSemanticsView`, `Counting.DagSemanticsLabels`, `Counting.DagSemanticsAncestors`, `Counting.ExecutableRefinementWeights`, `Counting.DagSemanticsTransport`, `Counting.RealizabilityCertificate`, `Counting.RealizabilityVerifierGraph`, `Counting.RealizabilityVerifier`, `Counting.RealizabilityVerifierTransport`, `Counting.RealizabilityVerifierCorrectness`, `Counting.RealizabilityVerifierCounts`, `Counting.BalancedVertex`, `Counting.BalancedVertexCounts`, `Counting.CountAllocation`, `Counting.RealizabilityAllocation`, `Counting.RealizabilityConstructionEliminate`, `Counting.RealizabilityConstructionGraph`, `Counting.RealizabilityConstructionAllocation`, `Counting.RealizabilityConstructionConnected`, `Counting.RealizabilityConstructionTransport`, `Counting.RealizabilityConstructionMany`, `Counting.VistaIsomorphism`, `Counting.VistaIsomorphismActual`, `Counting.RealizabilityConstructionHistory`, `Counting.RealizabilityConstructionRound`, `Counting.RealizabilitySufficiency`, `Counting.RealizabilitySingleton`, `Counting.RealizabilitySelected`, `Counting.RealizabilityBalance`, `Counting.RealizabilityConnected`, `Counting.RealizabilityNecessity` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ADDN_P01_02`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_c9.hex_92.Def_ADDN_P01_02

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
theorem stored_levels_subset_bottom (vista : Vista) (valid : vista.valid = true)
    (i : Nat) (inside : i < vista.nodes.size) (r : Nat) :
    levels (vista.node i).level (decodeNode vista (vista.node i).level i) r ⊆
      levels (vista.node vista.bottom).level vista.denotes r := by
  have all := valid_nodes_induction vista valid (fun i => ∀ r,
    levels (vista.node i).level (decodeNode vista (vista.node i).level i) r ⊆
      levels (vista.node vista.bottom).level vista.denotes r) (by intro r; exact Finset.Subset.refl _)
    (by
      intro j hj seen p hp r
      have nonzero : (vista.node j).level ≠ 0 := by
        intro hz
        have hn := (nodeValid_zero vista j (nodeValid_of_valid vista valid j hj) hz).1
        rw [hn] at hp
        contradiction
      obtain ⟨q, hq, _, level, _, _, _⟩ :=
        nodeValid_positive vista j (nodeValid_of_valid vista valid j hj) nonzero
      have heq : q = p := Option.some.inj (hq.symm.trans hp)
      subst q
      apply Finset.Subset.trans ?_ (seen r)
      rw [← level]
      have parentHistory : (decodeNode vista ((vista.node p).level + 1) j).1 =
          decodeNode vista (vista.node p).level p := by
        simp only [decodeNode, hp, Option.getD_some]
      simpa only [parentHistory] using levels_parent_subset (vista.node p).level r
        (decodeNode vista ((vista.node p).level + 1) j))
    (by
      intro j hj seen edge he r
      have nonzero : (vista.node j).level ≠ 0 := by
        intro hz
        have hn := (nodeValid_zero vista j (nodeValid_of_valid vista valid j hj) hz).2.2
        rw [hn] at he
        contradiction
      obtain ⟨_, _, _, _, _, sorted, incoming⟩ :=
        nodeValid_positive vista j (nodeValid_of_valid vista valid j hj) nonzero
      have level := (incoming edge he).2
      have positive := (sparse_of_countsSorted _ sorted).2 edge he
      have member : decodeNode vista (vista.node edge.1).level edge.1 ∈
          (decodeNode vista ((vista.node edge.1).level + 1) j).2.2 := by
        exact (mem_bundleMessages _ _ _).mpr ⟨edge, he, positive, rfl⟩
      apply Finset.Subset.trans ?_ (seen r)
      rw [← level]
      exact levels_message_subset (vista.node edge.1).level r _ _ member)
  exact all i inside r
theorem stored_history_visible (vista : Vista) (valid : vista.valid = true)
    (i : Nat) (inside : i < vista.nodes.size) :
    decodeNode vista (vista.node i).level i ∈
      levels (vista.node vista.bottom).level vista.denotes (vista.node i).level := by
  apply stored_levels_subset_bottom vista valid i inside (vista.node i).level
  simp only [levels_self, Finset.mem_singleton]
theorem visible_history_stored (vista : Vista) (valid : vista.valid = true)
    (depth i : Nat) (inside : i < vista.nodes.size) (level : (vista.node i).level = depth)
    (r : Nat) (H : Counting.FullHistory r)
    (visible : H ∈ levels depth (decodeNode vista depth i) r) : H ∈ decodedLevel vista r := by
  induction depth generalizing i with
  | zero =>
      have rzero : r = 0 := by
        by_contra hn
        rw [levels_above 0 r _ (by omega)] at visible
        exact Finset.notMem_empty H visible
      subst r
      have heq : H = decodeNode vista 0 i := by simpa only [levels_self, Finset.mem_singleton] using visible
      exact (mem_decodedLevel _ _ _).mpr ⟨i, inside, level, heq.symm⟩
  | succ depth ih =>
      by_cases rtop : r = depth + 1
      · subst r
        have heq : H = decodeNode vista (depth + 1) i := by
          simpa only [levels_self, Finset.mem_singleton] using visible
        exact (mem_decodedLevel _ _ _).mpr ⟨i, inside, level, heq.symm⟩
      have below : r ≤ depth := by
        by_contra hn
        have above : depth + 1 < r := by omega
        rw [levels_above (depth + 1) r _ above] at visible
        exact Finset.notMem_empty H visible
      obtain ⟨p, hp, hpi, hpl, _, _, incoming⟩ :=
        nodeValid_positive vista i (nodeValid_of_valid vista valid i inside) (by omega)
      rw [levels_succ_of_le depth r _ below] at visible
      rcases Finset.mem_union.mp visible with own | message
      · apply ih p (hpi.trans inside) (by omega)
        simpa only [decodeNode, hp, Option.getD_some] using own
      · obtain ⟨M, member, occurs⟩ := Finset.mem_biUnion.mp message
        obtain ⟨edge, he, _, equal⟩ := (mem_bundleMessages _ _ _).mp (Multiset.mem_toFinset.mp member)
        obtain ⟨hei, hel⟩ := incoming edge he
        apply ih edge.1 (hei.trans inside) (by omega)
        simpa only [equal] using occurs
theorem decodedLevel_eq_levels (vista : Vista) (valid : vista.valid = true) (r : Nat) :
    decodedLevel vista r = levels (vista.node vista.bottom).level vista.denotes r := by
  classical
  ext H
  constructor
  · intro h
    obtain ⟨i, inside, level, equal⟩ := (mem_decodedLevel _ _ _).mp h
    have seen := stored_history_visible vista valid i inside
    rw [level, equal] at seen
    exact seen
  · intro h
    have inside : vista.bottom < vista.nodes.size := by
      simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
      exact valid.1.1.1
    exact visible_history_stored vista valid (vista.node vista.bottom).level vista.bottom inside rfl r H h
theorem levelNodes_length_eq_visible_card (vista : Vista) (valid : vista.valid = true) (r : Nat) :
    (levelNodes vista r).length =
      (levels (vista.node vista.bottom).level vista.denotes r).card := by
  classical
  rw [← decodedLevel_eq_levels vista valid]
  unfold decodedLevel
  rw [Finset.card_image_iff.mpr]
  · exact (List.toFinset_card_of_nodup (levelNodes_nodup vista r)).symm
  · intro i hi j hj equal
    have hi' : i < vista.nodes.size ∧ (vista.node i).level = r := by
      simpa only [Finset.mem_coe, List.mem_toFinset, levelNodes, List.mem_filter,
        List.mem_range, beq_iff_eq] using hi
    have hj' : j < vista.nodes.size ∧ (vista.node j).level = r := by
      simpa only [Finset.mem_coe, List.mem_toFinset, levelNodes, List.mem_filter,
        List.mem_range, beq_iff_eq] using hj
    exact decodeNode_injective vista valid r i j hi'.1 hj'.1 hi'.2 hj'.2 equal
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
def rootInput : (depth : Nat) → Counting.FullHistory depth → Bool
  | 0, H => H
  | depth + 1, H => rootInput depth H.1
theorem rootInput_cast (a b : Nat) (equal : a = b) (H : Counting.FullHistory a) :
    rootInput b (cast (congrArg Counting.FullHistory equal) H) = rootInput a H := by
  subst b
  rfl
theorem blackAncestor_zero_eq_rootInput (d : Nat) (H : Counting.FullHistory (0 + d)) :
    blackAncestor 0 d H = rootInput (0 + d) H := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih H.1
theorem input_eq_rootInput (depth : Nat) (H : Counting.FullHistory depth) :
    input depth H = rootInput depth H := by
  unfold input ancestor
  rw [dif_pos (Nat.zero_le depth), blackAncestor_zero_eq_rootInput]
  exact rootInput_cast depth (0 + (depth - 0)) (Nat.add_sub_of_le (Nat.zero_le depth)).symm H
theorem rootInput_decode (vista : Vista) (valid : vista.valid = true)
    (depth i : Nat) (inside : i < vista.nodes.size) (level : (vista.node i).level = depth) :
    rootInput depth (decodeNode vista depth i) = (vista.node i).leader := by
  induction depth generalizing i with
  | zero => rfl
  | succ depth ih =>
      obtain ⟨p, hp, hpi, hpl, leader, _, _⟩ :=
        nodeValid_positive vista i (nodeValid_of_valid vista valid i inside) (by omega)
      simp only [rootInput, decodeNode, hp, Option.getD_some]
      exact (ih p (hpi.trans inside) (by omega)).trans leader
theorem input_decode (vista : Vista) (valid : vista.valid = true)
    (depth i : Nat) (inside : i < vista.nodes.size) (level : (vista.node i).level = depth) :
    input depth (decodeNode vista depth i) = (vista.node i).leader := by
  rw [input_eq_rootInput]
  exact rootInput_decode vista valid depth i inside level
theorem parent_decode (vista : Vista) (depth i p : Nat) (hp : (vista.node i).parent = some p) :
    parent depth (decodeNode vista (depth + 1) i) = decodeNode vista depth p := by
  simp only [parent, decodeNode, hp, Option.getD_some]
theorem degree_decode (vista : Vista) (depth i : Nat) :
    degree depth (decodeNode vista (depth + 1) i) = (vista.node i).degree := rfl
theorem lookup_eq_bundleCount (bundles : List (Nat × Nat)) (sparse : Sparse bundles) (key : Nat) :
    ((bundles.find? fun edge => edge.1 == key).map Prod.snd).getD 0 = bundleCount key bundles := by
  induction bundles with
  | nil => rfl
  | cons edge rest ih =>
      rcases edge with ⟨i, c⟩
      by_cases equal : i = key
      · subst i
        rw [bundleCount_head _ _ _ sparse]
        simp
      · have hb : (i == key) = false := beq_eq_false_iff_ne.mpr equal
        simp only [List.find?_cons, hb, equal, if_false, bundleCount, zero_add]
        exact ih (sparse_tail _ _ sparse)
theorem red_decode (vista : Vista) (valid : vista.valid = true)
    (depth old new : Nat) (oldInside : old < vista.nodes.size) (newInside : new < vista.nodes.size)
    (oldLevel : (vista.node old).level = depth) (newLevel : (vista.node new).level = depth + 1) :
    red depth (decodeNode vista depth old) (decodeNode vista (depth + 1) new) =
      countFrom (vista.node new) old := by
  classical
  obtain ⟨_, _, _, _, _, sorted, incoming⟩ :=
    nodeValid_positive vista new (nodeValid_of_valid vista valid new newInside) (by omega)
  change (bundleMessages (decodeNode vista depth) (vista.node new).incoming).count
    (decodeNode vista depth old) = _
  rw [bundleMessages_count (decodeNode vista depth) old (vista.node new).incoming]
  · exact (lookup_eq_bundleCount _ (sparse_of_countsSorted _ sorted) old).symm
  · intro edge he
    obtain ⟨hei, hel⟩ := incoming edge he
    exact ⟨decodeNode_injective vista valid depth edge.1 old (hei.trans newInside) oldInside
      (by omega) oldLevel, fun h => congrArg (decodeNode vista depth) h⟩
end Counting.Executable
end
section
namespace Counting.Executable
open Counting.TimingProtocolLocal
theorem decodeNode_cast (vista : Vista) (a b : Nat) (equal : a = b) (i : Nat) :
    cast (congrArg Counting.FullHistory equal) (decodeNode vista a i) = decodeNode vista b i := by
  subst b
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem ascend_decode (vista : Vista) (valid : vista.valid = true) (r d i : Nat)
    (inside : i < vista.nodes.size) (level : (vista.node i).level = r + d) :
    ∃ j, j < vista.nodes.size ∧ (vista.node j).level = r ∧ ascend vista d i = some j ∧
      decodeNode vista r j = blackAncestor r d (decodeNode vista (r + d) i) := by
  induction d generalizing i with
  | zero => exact ⟨i, inside, level, rfl, rfl⟩
  | succ d ih =>
      obtain ⟨p, hp, hpi, hpl, _, _, _⟩ :=
        nodeValid_positive vista i (nodeValid_of_valid vista valid i inside) (by omega)
      obtain ⟨j, hj, lj, asc, hist⟩ := ih p (hpi.trans inside) (by omega)
      refine ⟨j, hj, lj, ?_, ?_⟩
      · simp only [ascend, hp, Option.bind_some, asc]
      · change decodeNode vista r j = blackAncestor r d (decodeNode vista (r + d + 1) i).1
        rw [show (decodeNode vista (r + d + 1) i).1 = decodeNode vista (r + d) p from
          parent_decode vista (r + d) i p hp]
        exact hist
theorem ascend_eq_iff_blackAncestor (vista : Vista) (valid : vista.valid = true) (r d i j : Nat)
    (inside : i < vista.nodes.size) (level : (vista.node i).level = r + d)
    (targetInside : j < vista.nodes.size) (targetLevel : (vista.node j).level = r) :
    ascend vista d i = some j ↔
      blackAncestor r d (decodeNode vista (r + d) i) = decodeNode vista r j := by
  obtain ⟨k, hk, lk, asc, hist⟩ := ascend_decode vista valid r d i inside level
  constructor
  · intro accepted
    have equal : k = j := Option.some.inj (asc.symm.trans accepted)
    exact hist.symm.trans (congrArg (decodeNode vista r) equal)
  · intro equal
    have same := decodeNode_injective vista valid r k j hk targetInside lk targetLevel (hist.trans equal)
    exact asc.trans (congrArg some same)
theorem ascend_eq_iff_ancestor (vista : Vista) (valid : vista.valid = true) (r t i j : Nat)
    (within : r ≤ t) (inside : i < vista.nodes.size) (level : (vista.node i).level = t)
    (targetInside : j < vista.nodes.size) (targetLevel : (vista.node j).level = r) :
    ascend vista (t - r) i = some j ↔
      ancestor r t (decodeNode vista t i) = decodeNode vista r j := by
  unfold ancestor
  rw [dif_pos within, decodeNode_cast vista t (r + (t - r))
    (Nat.add_sub_of_le within).symm i]
  exact ascend_eq_iff_blackAncestor vista valid r (t - r) i j inside
    (level.trans (Nat.add_sub_of_le within).symm) targetInside targetLevel
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def assignEntries (entries : List (Nat × Nat)) (weights : Array Nat) : Array Nat :=
  entries.foldl (fun state entry => state.set! entry.1 entry.2) weights
def propagateLevel (vista : Vista) (weights : Array Nat) (r : Nat) : Array Nat :=
  (levelNodes vista r).foldl (fun state node =>
    state.set! node ((children vista node (r + 1)).map (fun c => state[c]?.getD 0)).sum) weights
def propagateDown (vista : Vista) (bound : Nat) (weights : Array Nat) : Array Nat :=
  (List.range bound).reverse.foldl (propagateLevel vista) weights
theorem propagateWeights_eq_fold (vista : Vista) (anchor : Nat) (natural : Array Nat) :
    propagateWeights vista anchor natural =
      propagateDown vista anchor (assignEntries ((levelNodes vista anchor).zip natural.toList)
        (Array.replicate vista.nodes.size 0)) := by
  simp only [propagateWeights, List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl
theorem assignEntries_size (entries : List (Nat × Nat)) (weights : Array Nat) :
    (assignEntries entries weights).size = weights.size := by
  induction entries generalizing weights with
  | nil => rfl
  | cons edge rest ih => exact (ih _).trans (by simp)
theorem assignEntries_unchanged (entries : List (Nat × Nat)) (weights : Array Nat) (key : Nat)
    (absent : ∀ edge ∈ entries, edge.1 ≠ key) :
    (assignEntries entries weights)[key]?.getD 0 = weights[key]?.getD 0 := by
  induction entries generalizing weights with
  | nil => rfl
  | cons edge rest ih =>
      change (assignEntries rest (weights.set! edge.1 edge.2))[key]?.getD 0 = _
      rw [ih _ (fun e he => absent e (by simp [he]))]
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
        if_neg (absent edge (by simp))]
theorem assignEntries_entry (entries : List (Nat × Nat)) (weights : Array Nat)
    (distinct : (entries.map Prod.fst).Nodup) (key value : Nat)
    (present : (key, value) ∈ entries) (inside : key < weights.size) :
    (assignEntries entries weights)[key]?.getD 0 = value := by
  induction entries generalizing weights with
  | nil => contradiction
  | cons edge rest ih =>
      obtain ⟨notMem, tailDistinct⟩ := List.nodup_cons.mp distinct
      rcases List.mem_cons.mp present with rfl | present
      · change (assignEntries rest (weights.set! key value))[key]?.getD 0 = _
        rw [assignEntries_unchanged rest _ key (by
          intro e he equal
          exact notMem (List.mem_map.mpr ⟨e, he, equal⟩))]
        simp [inside]
      · exact ih _ tailDistinct present (by simpa using inside)
theorem mem_levelNodes (vista : Vista) (r i : Nat) :
    i ∈ levelNodes vista r ↔ i < vista.nodes.size ∧ (vista.node i).level = r := by
  simp only [levelNodes, List.mem_filter, List.mem_range, beq_iff_eq]
theorem child_level (vista : Vista) (parent r child : Nat) (member : child ∈ children vista parent r) :
    child < vista.nodes.size ∧ (vista.node child).level = r := by
  have h := (List.mem_filter.mp member).1
  exact (mem_levelNodes vista r child).mp h
theorem assign_anchor_coordinate (vista : Vista) (anchor : Nat) (natural : Array Nat)
    (size : natural.size = (levelNodes vista anchor).length)
    (j : Fin (levelNodes vista anchor).length) :
    (assignEntries ((levelNodes vista anchor).zip natural.toList)
      (Array.replicate vista.nodes.size 0))[(levelNodes vista anchor)[j.val]]?.getD 0 =
      natural[j.val]?.getD 0 := by
  have naturalInside : j.val < natural.size := by rw [size]; exact j.isLt
  have distinct : (((levelNodes vista anchor).zip natural.toList).map Prod.fst).Nodup := by
    rw [List.map_fst_zip]
    · exact levelNodes_nodup vista anchor
    · simpa only [Array.length_toList, size] using le_refl (levelNodes vista anchor).length
  have pairInside : j.val < ((levelNodes vista anchor).zip natural.toList).length := by
    simpa only [List.length_zip, Array.length_toList, size, min_self] using j.isLt
  have pairMem := List.getElem_mem pairInside
  have pair : ((levelNodes vista anchor)[j.val], natural[j.val]?.getD 0) ∈
      (levelNodes vista anchor).zip natural.toList := by
    simpa only [List.getElem_zip, Array.getElem_toList, Array.getElem?_eq_getElem naturalInside,
      Option.getD_some] using pairMem
  apply assignEntries_entry _ _ distinct _ _ pair
  simpa only [Array.size_replicate] using
    ((mem_levelNodes vista anchor _).mp (List.getElem_mem j.isLt)).1
def updateNodes (vista : Vista) (r : Nat) (nodes : List Nat) (weights : Array Nat) : Array Nat :=
  nodes.foldl (fun state node =>
    state.set! node ((children vista node (r + 1)).map (fun c => state[c]?.getD 0)).sum) weights
theorem updateNodes_size (vista : Vista) (r : Nat) (nodes : List Nat) (weights : Array Nat) :
    (updateNodes vista r nodes weights).size = weights.size := by
  induction nodes generalizing weights with
  | nil => rfl
  | cons i rest ih => exact (ih _).trans (by simp)
theorem updateNodes_unchanged (vista : Vista) (r : Nat) (nodes : List Nat)
    (weights : Array Nat) (key : Nat) (absent : key ∉ nodes) :
    (updateNodes vista r nodes weights)[key]?.getD 0 = weights[key]?.getD 0 := by
  induction nodes generalizing weights with
  | nil => rfl
  | cons i rest ih =>
      have unequal : i ≠ key := by intro h; apply absent; simp [h]
      have tail : key ∉ rest := fun h => absent (by simp [h])
      change (updateNodes vista r rest (weights.set! i _))[key]?.getD 0 = _
      rw [ih _ tail]
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg unequal]
theorem updateNodes_entry (vista : Vista) (r : Nat) (nodes : List Nat) (weights : Array Nat)
    (size : weights.size = vista.nodes.size) (distinct : nodes.Nodup)
    (atLevel : ∀ i ∈ nodes, i ∈ levelNodes vista r) (key : Nat) (present : key ∈ nodes) :
    (updateNodes vista r nodes weights)[key]?.getD 0 =
      ((children vista key (r + 1)).map (fun c => weights[c]?.getD 0)).sum := by
  induction nodes generalizing weights with
  | nil => contradiction
  | cons i rest ih =>
      obtain ⟨notMem, tailDistinct⟩ := List.nodup_cons.mp distinct
      have iLevel := (mem_levelNodes vista r i).mp (atLevel i (by simp))
      rcases List.mem_cons.mp present with rfl | present
      · change (updateNodes vista r rest (weights.set! key _))[key]?.getD 0 = _
        rw [updateNodes_unchanged vista r rest _ key notMem]
        have inside : key < weights.size := by rw [size]; exact iLevel.1
        simp [inside]
      · change (updateNodes vista r rest (weights.set! i _))[key]?.getD 0 = _
        rw [ih _ (by simpa using size) tailDistinct (fun j hj => atLevel j (by simp [hj])) present]
        apply congrArg List.sum
        apply List.map_congr_left
        intro child hc
        have childLevel := (child_level vista key (r + 1) child hc).2
        have unequal : i ≠ child := by intro h; subst child; omega
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg unequal]
theorem propagateLevel_size (vista : Vista) (r : Nat) (weights : Array Nat) :
    (propagateLevel vista weights r).size = weights.size :=
  updateNodes_size vista r (levelNodes vista r) weights
theorem propagateLevel_unchanged (vista : Vista) (r : Nat) (weights : Array Nat) (key : Nat)
    (different : (vista.node key).level ≠ r) :
    (propagateLevel vista weights r)[key]?.getD 0 = weights[key]?.getD 0 := by
  apply updateNodes_unchanged vista r (levelNodes vista r) weights key
  intro h
  exact different ((mem_levelNodes vista r key).mp h).2
theorem propagateLevel_entry (vista : Vista) (r : Nat) (weights : Array Nat)
    (size : weights.size = vista.nodes.size) (key : Nat) (present : key ∈ levelNodes vista r) :
    (propagateLevel vista weights r)[key]?.getD 0 =
      ((children vista key (r + 1)).map (fun c => weights[c]?.getD 0)).sum :=
  updateNodes_entry vista r (levelNodes vista r) weights size (levelNodes_nodup vista r)
    (fun _ h => h) key present
theorem propagateDown_succ (vista : Vista) (bound : Nat) (weights : Array Nat) :
    propagateDown vista (bound + 1) weights =
      propagateDown vista bound (propagateLevel vista weights bound) := by
  simp only [propagateDown, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.foldl_cons]
theorem propagateDown_size (vista : Vista) (bound : Nat) (weights : Array Nat) :
    (propagateDown vista bound weights).size = weights.size := by
  induction bound generalizing weights with
  | zero => rfl
  | succ bound ih => rw [propagateDown_succ, ih, propagateLevel_size]
theorem propagateDown_unchanged (vista : Vista) (bound : Nat) (weights : Array Nat) (key : Nat)
    (above : bound ≤ (vista.node key).level) :
    (propagateDown vista bound weights)[key]?.getD 0 = weights[key]?.getD 0 := by
  induction bound generalizing weights with
  | zero => rfl
  | succ bound ih =>
      rw [propagateDown_succ, ih _ (by omega), propagateLevel_unchanged vista bound weights key (by omega)]
theorem propagateDown_backward (vista : Vista) (bound : Nat) (weights : Array Nat)
    (size : weights.size = vista.nodes.size) (r : Nat) (below : r < bound)
    (key : Nat) (present : key ∈ levelNodes vista r) :
    (propagateDown vista bound weights)[key]?.getD 0 =
      ((children vista key (r + 1)).map
        (fun c => (propagateDown vista bound weights)[c]?.getD 0)).sum := by
  induction bound generalizing weights r with
  | zero => omega
  | succ bound ih =>
      rw [propagateDown_succ]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ below) with less | equal
      · exact ih _ ((propagateLevel_size vista bound weights).trans size) r less present
      · subst r
        have keyLevel := (mem_levelNodes vista bound key).mp present
        rw [propagateDown_unchanged vista bound _ key (by omega),
          propagateLevel_entry vista bound weights size key present]
        apply congrArg List.sum
        apply List.map_congr_left
        intro child hc
        have childLevel := (child_level vista key (bound + 1) child hc).2
        rw [propagateDown_unchanged vista bound _ child (by omega),
          propagateLevel_unchanged vista bound weights child (by omega)]
theorem propagateWeights_size (vista : Vista) (anchor : Nat) (natural : Array Nat) :
    (propagateWeights vista anchor natural).size = vista.nodes.size := by
  rw [propagateWeights_eq_fold, propagateDown_size, assignEntries_size, Array.size_replicate]
theorem propagateWeights_anchor (vista : Vista) (anchor : Nat) (natural : Array Nat)
    (size : natural.size = (levelNodes vista anchor).length)
    (j : Fin (levelNodes vista anchor).length) :
    (propagateWeights vista anchor natural)[(levelNodes vista anchor)[j.val]]?.getD 0 =
      natural[j.val]?.getD 0 := by
  rw [propagateWeights_eq_fold, propagateDown_unchanged]
  · exact assign_anchor_coordinate vista anchor natural size j
  · exact le_of_eq ((mem_levelNodes vista anchor _).mp (List.getElem_mem j.isLt)).2.symm
theorem propagateWeights_backward (vista : Vista) (anchor : Nat) (natural : Array Nat)
    (r : Nat) (below : r < anchor) (key : Nat) (present : key ∈ levelNodes vista r) :
    (propagateWeights vista anchor natural)[key]?.getD 0 =
      ((children vista key (r + 1)).map
        (fun c => (propagateWeights vista anchor natural)[c]?.getD 0)).sum := by
  rw [propagateWeights_eq_fold]
  exact propagateDown_backward vista anchor _
    (by rw [assignEntries_size, Array.size_replicate]) r below key present
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
open scoped BigOperators
theorem level_decoding_injOn (vista : Vista) (valid : vista.valid = true) (r : Nat) :
    Set.InjOn (decodeNode vista r) ((levelNodes vista r).toFinset : Set Nat) := by
  intro i hi j hj equal
  have hi' := (mem_levelNodes vista r i).mp (List.mem_toFinset.mp hi)
  have hj' := (mem_levelNodes vista r j).mp (List.mem_toFinset.mp hj)
  exact decodeNode_injective vista valid r i j hi'.1 hj'.1 hi'.2 hj'.2 equal
theorem sum_decodedLevel {M : Type*} [AddCommMonoid M]
    (vista : Vista) (valid : vista.valid = true) (r : Nat) (f : Counting.FullHistory r → M) :
    (∑ H ∈ decodedLevel vista r, f H) =
      ((levelNodes vista r).map (fun i => f (decodeNode vista r i))).sum := by
  classical
  rw [decodedLevel, Finset.sum_image (level_decoding_injOn vista valid r)]
  exact List.sum_toFinset _ (levelNodes_nodup vista r)
theorem filter_decodedLevel (vista : Vista) (r : Nat) (P : Counting.FullHistory r → Prop)
    [DecidablePred P] :
    (decodedLevel vista r).filter P =
      ((levelNodes vista r).filter (fun i => decide (P (decodeNode vista r i)))).toFinset.image
        (decodeNode vista r) := by
  classical
  ext H
  simp only [decodedLevel, Finset.mem_filter, Finset.mem_image, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]
  aesop
theorem card_filter_decodedLevel (vista : Vista) (valid : vista.valid = true) (r : Nat)
    (P : Counting.FullHistory r → Prop) [DecidablePred P] :
    ((decodedLevel vista r).filter P).card =
      ((levelNodes vista r).filter (fun i => decide (P (decodeNode vista r i)))).length := by
  classical
  rw [filter_decodedLevel, Finset.card_image_iff.mpr]
  · exact List.toFinset_card_of_nodup ((levelNodes_nodup vista r).filter _)
  · intro i hi j hj equal
    apply level_decoding_injOn vista valid r
    · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
    · exact equal
theorem sum_filter_decodedLevel {M : Type*} [AddCommMonoid M]
    (vista : Vista) (valid : vista.valid = true) (r : Nat)
    (P : Counting.FullHistory r → Prop) [DecidablePred P] (f : Counting.FullHistory r → M) :
    (∑ H ∈ (decodedLevel vista r).filter P, f H) =
      (((levelNodes vista r).filter (fun i => decide (P (decodeNode vista r i)))).map
        (fun i => f (decodeNode vista r i))).sum := by
  classical
  rw [filter_decodedLevel, Finset.sum_image]
  · exact List.sum_toFinset _ ((levelNodes_nodup vista r).filter _)
  · intro i hi j hj equal
    apply level_decoding_injOn vista valid r
    · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
    · exact equal
noncomputable def decodedWeight (vista : Vista) (weights : Array Nat)
    (r : Nat) (H : Counting.FullHistory r) : Nat := by
  classical
  exact if h : ∃ i ∈ levelNodes vista r, decodeNode vista r i = H then
    weights[h.choose]?.getD 0 else 0
theorem decodedWeight_decode (vista : Vista) (valid : vista.valid = true) (weights : Array Nat)
    (r i : Nat) (present : i ∈ levelNodes vista r) :
    decodedWeight vista weights r (decodeNode vista r i) = weights[i]?.getD 0 := by
  classical
  unfold decodedWeight
  have found : ∃ j ∈ levelNodes vista r, decodeNode vista r j = decodeNode vista r i := ⟨i, present, rfl⟩
  rw [dif_pos found]
  have same : found.choose = i := level_decoding_injOn vista valid r
    (List.mem_toFinset.mpr found.choose_spec.1) (List.mem_toFinset.mpr present) found.choose_spec.2
  rw [same]
theorem parent_decode_eq_iff (vista : Vista) (valid : vista.valid = true) (r old new : Nat)
    (oldPresent : old ∈ levelNodes vista r) (newPresent : new ∈ levelNodes vista (r + 1)) :
    parent r (decodeNode vista (r + 1) new) = decodeNode vista r old ↔
      (vista.node new).parent = some old := by
  have oldInfo := (mem_levelNodes vista r old).mp oldPresent
  have newInfo := (mem_levelNodes vista (r + 1) new).mp newPresent
  obtain ⟨p, hp, hpi, hpl, _, _, _⟩ :=
    nodeValid_positive vista new (nodeValid_of_valid vista valid new newInfo.1) (by omega)
  rw [parent_decode vista r new p hp]
  constructor
  · intro equal
    have same : p = old := decodeNode_injective vista valid r p old (hpi.trans newInfo.1)
      oldInfo.1 (by omega) oldInfo.2 equal
    exact hp.trans (congrArg some same)
  · intro equal
    exact congrArg (decodeNode vista r) (Option.some.inj (hp.symm.trans equal))
theorem decoded_children_filter (vista : Vista) (valid : vista.valid = true) (r old : Nat)
    (oldPresent : old ∈ levelNodes vista r) :
    (levelNodes vista (r + 1)).filter (fun i =>
      decide (parent r (decodeNode vista (r + 1) i) = decodeNode vista r old)) =
      children vista old (r + 1) := by
  classical
  unfold children
  apply List.filter_congr
  intro i hi
  simp only [parent_decode_eq_iff vista valid r old i oldPresent hi]
  by_cases equal : (vista.node i).parent = some old <;> simp [equal]
theorem decoded_children_card (vista : Vista) (valid : vista.valid = true) (r old : Nat)
    (oldPresent : old ∈ levelNodes vista r) :
    ((decodedLevel vista (r + 1)).filter (fun H => parent r H = decodeNode vista r old)).card =
      (children vista old (r + 1)).length := by
  classical
  rw [card_filter_decodedLevel vista valid, decoded_children_filter vista valid r old oldPresent]
theorem decoded_parent_visible (vista : Vista) (valid : vista.valid = true) (r : Nat)
    (H : Counting.FullHistory (r + 1)) (present : H ∈ decodedLevel vista (r + 1)) :
    parent r H ∈ decodedLevel vista r := by
  obtain ⟨i, inside, level, rfl⟩ := (mem_decodedLevel vista (r + 1) H).mp present
  obtain ⟨p, hp, hpi, hpl, _, _, _⟩ :=
    nodeValid_positive vista i (nodeValid_of_valid vista valid i inside) (by omega)
  rw [parent_decode vista r i p hp]
  exact (mem_decodedLevel vista r _).mpr ⟨p, hpi.trans inside, by omega, rfl⟩
theorem levelNodes_nonempty_of_le (vista : Vista) (valid : vista.valid = true) (r : Nat)
    (within : r ≤ (vista.node vista.bottom).level) : (levelNodes vista r) ≠ [] := by
  have inside : vista.bottom < vista.nodes.size := by
    simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  obtain ⟨i, hi, li, _, _⟩ := ascend_decode vista valid r
    ((vista.node vista.bottom).level - r) vista.bottom inside (Nat.add_sub_of_le within).symm
  intro empty
  have present := (mem_levelNodes vista r i).mpr ⟨hi, li⟩
  rw [empty] at present
  contradiction
theorem sum_decoded_children (vista : Vista) (valid : vista.valid = true) (weights : Array Nat)
    (r old : Nat) (present : old ∈ levelNodes vista r) :
    (∑ H ∈ (decodedLevel vista (r + 1)).filter (fun H => parent r H = decodeNode vista r old),
      decodedWeight vista weights (r + 1) H) =
      ((children vista old (r + 1)).map (fun i => weights[i]?.getD 0)).sum := by
  classical
  rw [sum_filter_decodedLevel vista valid, decoded_children_filter vista valid r old present]
  apply congrArg List.sum
  apply List.map_congr_left
  intro child hc
  exact decodedWeight_decode vista valid weights (r + 1) child (List.mem_filter.mp hc).1
theorem decoded_descendants_card (vista : Vista) (valid : vista.valid = true) (r t old : Nat)
    (within : r ≤ t) (present : old ∈ levelNodes vista r) :
    ((decodedLevel vista t).filter (fun H => ancestor r t H = decodeNode vista r old)).card =
      ((levelNodes vista t).filter (fun i => ascend vista (t - r) i == some old)).length := by
  classical
  rw [card_filter_decodedLevel vista valid]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have oldInfo := (mem_levelNodes vista r old).mp present
  have newInfo := (mem_levelNodes vista t i).mp hi
  simp only [← ascend_eq_iff_ancestor vista valid r t i old within newInfo.1 newInfo.2 oldInfo.1 oldInfo.2]
  by_cases equal : ascend vista (t - r) i = some old <;> simp [equal]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting
open TimingProtocolLocal
abbrev Counts := ∀ r, FullHistory r → ℕ
abbrev Levels := ∀ r, Finset (FullHistory r)
noncomputable def children (visible : Levels) (r : ℕ) (u : FullHistory r) : Finset (FullHistory (r + 1)) :=
  (visible (r + 1)).filter (fun v => parent r v = u)
noncomputable def childCount (visible : Levels) (k : Counts) (r : ℕ) (u : FullHistory r) : ℕ :=
  ∑ v ∈ children visible r u, k (r + 1) v
noncomputable def leaving (visible : Levels) (k : Counts) (r : ℕ) (u : FullHistory r) : ℕ :=
  k r u - childCount visible k r u
noncomputable def supply (visible : Levels) (k : Counts) (r : ℕ) (u : FullHistory r) : ℕ :=
  ∑ v ∈ children visible r u, k (r + 1) v * degree r v
noncomputable def demand (visible : Levels) (k : Counts) (r : ℕ) (u : FullHistory r) : ℕ :=
  ∑ v ∈ visible (r + 1), k (r + 1) v * red r u v
noncomputable def hidden (N : ℕ) (visible : Levels) (k : Counts) (r : ℕ) : ℕ :=
  N - ∑ v ∈ visible (r + 1), k (r + 1) v
noncomputable def initialCount (visible : Levels) (k : Counts) (b : Bool) : ℕ :=
  if (b : FullHistory 0) ∈ visible 0 then k 0 b else 0
abbrev VisibleNode (visible : Levels) (r : ℕ) := {H : FullHistory r // H ∈ visible r}
noncomputable def outsideSize (N : ℕ) (visible : Levels) (k : Counts) (r : ℕ) : ℕ :=
  if 0 < hidden N visible k r then 1 else 0
abbrev RoundVertex (N : ℕ) (visible : Levels) (k : Counts) (r : ℕ) :=
  VisibleNode visible (r + 1) ⊕ (VisibleNode visible r ⊕ Fin (outsideSize N visible k r))
def roundArc (N : ℕ) (visible : Levels) (k : Counts) (r : ℕ) :
    RoundVertex N visible k r → RoundVertex N visible k r → Prop
  | .inl v, .inr (.inl u) => parent r v.val = u.val ∧ 0 < degree r v.val
  | .inr (.inl u), .inl v => 0 < red r u.val v.val
  | .inr (.inr _), .inr (.inl u) => 0 < leaving visible k r u.val
  | .inr (.inl u), .inr (.inr _) =>
      0 < leaving visible k r u.val ∨ demand visible k r u.val < supply visible k r u.val
  | _, _ => False
structure Certificate (ell N t : ℕ) (H : FullHistory t) (k : Counts) : Prop where
  leaders_positive : 0 < ell
  order_ge_leaders : ell ≤ N
  positive : ∀ r, r ≤ t → ∀ v ∈ levels t H r, 0 < k r v
  bottom_one : k t H = 1
  initial_leaders : initialCount (levels t H) k true ≤ ell
  initial_nonleaders : initialCount (levels t H) k false ≤ N - ell
  parent_visible : ∀ r, r < t → ∀ v ∈ levels t H (r + 1), parent r v ∈ levels t H r
  refinement : ∀ r, r < t → ∀ u ∈ levels t H r,
    childCount (levels t H) k r u ≤ k r u
  balance_full : ∀ r, r < t → hidden N (levels t H) k r = 0 →
    ∀ u ∈ levels t H r, supply (levels t H) k r u = demand (levels t H) k r u
  balance_no_leaving : ∀ r, r < t → 0 < hidden N (levels t H) k r →
    ∀ u ∈ levels t H r, leaving (levels t H) k r u = 0 →
      demand (levels t H) k r u ≤ supply (levels t H) k r u
  connected : ∀ r, r < t → 1 < N → StronglyConnected (roundArc N (levels t H) k r)
end Counting.Realizability
end
section
namespace Counting.RealizabilityVerifier
open DirectedCounting
def reachStep {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun v => ∃ u, u ∈ S ∧ arc u v = true)
def reachable {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) (source : V) : ℕ → Finset V
  | 0 => {source}
  | k + 1 => reachStep arc (reachable arc source k)
def connectedCheck {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) : Bool :=
  decide (∀ source, reachable arc source (Fintype.card V) = Finset.univ)
theorem mem_reachStep {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) (S : Finset V) (v : V) :
    v ∈ reachStep arc S ↔ v ∈ S ∨ ∃ u, u ∈ S ∧ arc u v = true := by
  simp [reachStep]
theorem reachable_mono {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) (source : V) {k l : ℕ} (bound : k ≤ l) :
    reachable arc source k ⊆ reachable arc source l := by
  induction bound with
  | refl => exact Finset.Subset.refl _
  | @step l bound ih => exact ih.trans (by intro v hv; exact (mem_reachStep _ _ _).mpr (Or.inl hv))
theorem reachable_sound {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) (source : V) (k : ℕ) :
    ∀ v ∈ reachable arc source k, Relation.ReflTransGen (fun a b => arc a b = true) source v := by
  induction k with
  | zero =>
      intro v hv
      have same : v = source := by simpa [reachable] using hv
      subst v
      exact Relation.ReflTransGen.refl
  | succ k ih =>
      intro v hv
      rcases (mem_reachStep _ _ _).mp hv with old | ⟨u, hu, edge⟩
      · exact ih v old
      · exact (ih u hu).tail edge
theorem connectedCheck_sound {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) (accepted : connectedCheck arc = true) :
    StronglyConnected (fun a b => arc a b = true) := by
  have all : ∀ source, reachable arc source (Fintype.card V) = Finset.univ := by
    simpa only [connectedCheck, decide_eq_true_eq] using accepted
  intro a b
  apply reachable_sound arc a (Fintype.card V) b
  rw [all a]
  exact Finset.mem_univ b
theorem reachStep_grows {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) (connected : StronglyConnected (fun a b => arc a b = true))
    (S : Finset V) (nonempty : S.Nonempty) (proper : S ≠ Finset.univ) :
    S.card < (reachStep arc S).card := by
  have outside : ∃ v, v ∉ S := by
    by_contra no
    apply proper
    exact Finset.eq_univ_of_forall (by simpa using no)
  obtain ⟨a, ha⟩ := nonempty
  obtain ⟨b, hb⟩ := outside
  obtain ⟨u, v, hu, hv, edge⟩ := exists_edge_leaving connected ⟨a, ha⟩ ⟨b, hb⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff]
  refine ⟨v, hv, ?_⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | old
  · exact (mem_reachStep _ _ _).mpr (Or.inr ⟨u, hu, edge⟩)
  · exact (mem_reachStep _ _ _).mpr (Or.inl old)
theorem reachable_complete {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) (connected : StronglyConnected (fun a b => arc a b = true))
    (source : V) : reachable arc source (Fintype.card V) = Finset.univ := by
  by_contra no
  have proper : ∀ k, k ≤ Fintype.card V → reachable arc source k ≠ Finset.univ := by
    intro k hk equal
    apply no
    apply Finset.eq_univ_of_forall
    intro v
    exact reachable_mono arc source hk (by simp [equal])
  have lower : ∀ k, k ≤ Fintype.card V → k + 1 ≤ (reachable arc source k).card := by
    intro k
    induction k with
    | zero => intro _; simp [reachable]
    | succ k ih =>
        intro hk
        have hk' : k ≤ Fintype.card V := by omega
        have nonempty : (reachable arc source k).Nonempty :=
          ⟨source, reachable_mono arc source (Nat.zero_le k) (by simp [reachable])⟩
        have grows := reachStep_grows arc connected _ nonempty (proper k hk')
        have previous := ih hk'
        change k + 1 + 1 ≤ (reachStep arc (reachable arc source k)).card
        omega
  have tooLarge := lower (Fintype.card V) (le_refl _)
  have atMost := Finset.card_le_univ (reachable arc source (Fintype.card V))
  omega
theorem connectedCheck_iff {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Bool) :
    connectedCheck arc = true ↔ StronglyConnected (fun a b => arc a b = true) := by
  refine ⟨connectedCheck_sound arc, fun connected => ?_⟩
  apply decide_eq_true
  exact reachable_complete arc connected
theorem connected_equiv {V W : Type*} (e : V ≃ W) (a : V → V → Prop) (b : W → W → Prop)
    (edges : ∀ u v, a u v ↔ b (e u) (e v)) : StronglyConnected a ↔ StronglyConnected b := by
  constructor
  · intro connected u v
    have path := (connected (e.symm u) (e.symm v)).lift e
      (fun x y h => (edges x y).mp h)
    simpa only [Function.onFun, e.apply_symm_apply] using path
  · intro connected u v
    have path := (connected (e u) (e v)).lift e.symm (by
      intro x y h
      apply (edges (e.symm x) (e.symm y)).mpr
      simpa only [e.apply_symm_apply] using h)
    simpa only [Function.onFun, e.symm_apply_apply] using path
end Counting.RealizabilityVerifier
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier
open Counting.Executable
abbrev LevelIndex (vista : Vista) (r : ℕ) :=
  {i : Fin vista.nodes.size // (vista.node i.val).level = r}
def weight (weights : Array ℕ) (i : ℕ) : ℕ := weights[i]?.getD 0
def childCount (vista : Vista) (weights : Array ℕ) (r old : ℕ) : ℕ :=
  ((children vista old (r + 1)).map (weight weights)).sum
def leaving (vista : Vista) (weights : Array ℕ) (r old : ℕ) : ℕ :=
  weight weights old - childCount vista weights r old
def supply (vista : Vista) (weights : Array ℕ) (r old : ℕ) : ℕ :=
  ((children vista old (r + 1)).map (fun i => weight weights i * (vista.node i).degree)).sum
def demand (vista : Vista) (weights : Array ℕ) (r old : ℕ) : ℕ :=
  ((levelNodes vista (r + 1)).map (fun i => weight weights i * countFrom (vista.node i) old)).sum
def hidden (N : ℕ) (vista : Vista) (weights : Array ℕ) (r : ℕ) : ℕ :=
  N - ((levelNodes vista (r + 1)).map (weight weights)).sum
def initialCount (vista : Vista) (weights : Array ℕ) (b : Bool) : ℕ :=
  ((levelNodes vista 0).map (fun i => if (vista.node i).leader = b then weight weights i else 0)).sum
def outsideSize (N : ℕ) (vista : Vista) (weights : Array ℕ) (r : ℕ) : ℕ :=
  if 0 < hidden N vista weights r then 1 else 0
abbrev RoundVertex (N : ℕ) (vista : Vista) (weights : Array ℕ) (r : ℕ) :=
  LevelIndex vista (r + 1) ⊕ (LevelIndex vista r ⊕ Fin (outsideSize N vista weights r))
def roundArc (N : ℕ) (vista : Vista) (weights : Array ℕ) (r : ℕ) :
    RoundVertex N vista weights r → RoundVertex N vista weights r → Bool
  | .inl v, .inr (.inl u) =>
      (vista.node v.val.val).parent == some u.val.val && 0 < (vista.node v.val.val).degree
  | .inr (.inl u), .inl v => 0 < countFrom (vista.node v.val.val) u.val.val
  | .inr (.inr _), .inr (.inl u) => 0 < leaving vista weights r u.val.val
  | .inr (.inl u), .inr (.inr _) =>
      0 < leaving vista weights r u.val.val || demand vista weights r u.val.val < supply vista weights r u.val.val
  | _, _ => false
def verify (vista : Vista) (weights : Array ℕ) (ell N : ℕ) : Bool :=
  vista.valid && weights.size == vista.nodes.size && decide (
    0 < ell ∧ ell ≤ N ∧
    (∀ i : Fin vista.nodes.size, 0 < weight weights i.val) ∧
    weight weights vista.bottom = 1 ∧
    initialCount vista weights true ≤ ell ∧
    initialCount vista weights false ≤ N - ell ∧
    ∀ r : Fin (vista.node vista.bottom).level,
      (∀ u : LevelIndex vista r.val, childCount vista weights r.val u.val.val ≤ weight weights u.val.val) ∧
      (hidden N vista weights r.val = 0 → ∀ u : LevelIndex vista r.val,
        supply vista weights r.val u.val.val = demand vista weights r.val u.val.val) ∧
      (0 < hidden N vista weights r.val → ∀ u : LevelIndex vista r.val,
        leaving vista weights r.val u.val.val = 0 →
          demand vista weights r.val u.val.val ≤ supply vista weights r.val u.val.val) ∧
      (1 < N → connectedCheck (roundArc N vista weights r.val) = true))
structure Checks (vista : Vista) (weights : Array ℕ) (ell N : ℕ) : Prop where
  valid : vista.valid = true
  length : weights.size = vista.nodes.size
  leaders_positive : 0 < ell
  order_ge_leaders : ell ≤ N
  positive : ∀ i : Fin vista.nodes.size, 0 < weight weights i.val
  bottom_one : weight weights vista.bottom = 1
  initial_leaders : initialCount vista weights true ≤ ell
  initial_nonleaders : initialCount vista weights false ≤ N - ell
  refinement : ∀ r, r < (vista.node vista.bottom).level → ∀ u : LevelIndex vista r,
    childCount vista weights r u.val.val ≤ weight weights u.val.val
  balance_full : ∀ r, r < (vista.node vista.bottom).level → hidden N vista weights r = 0 →
    ∀ u : LevelIndex vista r, supply vista weights r u.val.val = demand vista weights r u.val.val
  balance_no_leaving : ∀ r, r < (vista.node vista.bottom).level → 0 < hidden N vista weights r →
    ∀ u : LevelIndex vista r, leaving vista weights r u.val.val = 0 →
      demand vista weights r u.val.val ≤ supply vista weights r u.val.val
  connected : ∀ r, r < (vista.node vista.bottom).level → 1 < N →
    DirectedCounting.StronglyConnected (fun u v => roundArc N vista weights r u v = true)
theorem verify_iff_checks (vista : Vista) (weights : Array ℕ) (ell N : ℕ) :
    verify vista weights ell N = true ↔ Checks vista weights ell N := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨valid, length⟩, leaders, order, positive, bottom, leaderCount, nonleaderCount, rounds⟩
    refine ⟨valid, length, leaders, order, positive, bottom, leaderCount, nonleaderCount,
      ?_, ?_, ?_, ?_⟩
    · intro r hr; exact (rounds ⟨r, hr⟩).1
    · intro r hr; exact (rounds ⟨r, hr⟩).2.1
    · intro r hr; exact (rounds ⟨r, hr⟩).2.2.1
    · intro r hr hn
      exact (connectedCheck_iff _).mp ((rounds ⟨r, hr⟩).2.2.2 hn)
  · intro checks
    refine ⟨⟨checks.valid, checks.length⟩, checks.leaders_positive, checks.order_ge_leaders,
      checks.positive, checks.bottom_one, checks.initial_leaders, checks.initial_nonleaders, ?_⟩
    intro r
    exact ⟨checks.refinement r.val r.isLt, checks.balance_full r.val r.isLt,
      checks.balance_no_leaving r.val r.isLt,
      fun hn => (connectedCheck_iff _).mpr (checks.connected r.val r.isLt hn)⟩
end Counting.RealizabilityVerifier
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier
open Counting.Executable Counting.TimingProtocolLocal
open scoped BigOperators
theorem levelIndex_present (vista : Vista) (r : ℕ) (i : LevelIndex vista r) :
    i.val.val ∈ levelNodes vista r :=
  (mem_levelNodes _ _ _).mpr ⟨i.val.isLt, i.property⟩
theorem bottom_inside (vista : Vista) (valid : vista.valid = true) : vista.bottom < vista.nodes.size := by
  simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.1.1
theorem stored_level_le (vista : Vista) (valid : vista.valid = true) (i : Fin vista.nodes.size) :
    (vista.node i.val).level ≤ (vista.node vista.bottom).level := by
  have seen := stored_history_visible vista valid i.val i.isLt
  by_contra no
  rw [levels_above _ _ _ (by omega)] at seen
  exact Finset.notMem_empty _ seen
noncomputable def levelDecode (vista : Vista) (valid : vista.valid = true) (r : ℕ)
    (i : LevelIndex vista r) :
    Realizability.VisibleNode (levels (vista.node vista.bottom).level vista.denotes) r :=
  ⟨decodeNode vista r i.val.val, by
    rw [← decodedLevel_eq_levels vista valid]
    exact (mem_decodedLevel _ _ _).mpr ⟨i.val.val, i.val.isLt, i.property, rfl⟩⟩
theorem levelDecode_bijective (vista : Vista) (valid : vista.valid = true) (r : ℕ) :
    Function.Bijective (levelDecode vista valid r) := by
  constructor
  · intro i j same
    apply Subtype.ext
    apply Fin.ext
    exact decodeNode_injective vista valid r i.val.val j.val.val i.val.isLt j.val.isLt
      i.property j.property (congrArg Subtype.val same)
  · intro H
    rcases H with ⟨H, visible⟩
    rw [← decodedLevel_eq_levels vista valid] at visible
    obtain ⟨i, inside, level, same⟩ := (mem_decodedLevel _ _ _).mp visible
    exact ⟨⟨⟨i, inside⟩, level⟩, Subtype.ext same⟩
noncomputable def levelEquiv (vista : Vista) (valid : vista.valid = true) (r : ℕ) :
    LevelIndex vista r ≃ Realizability.VisibleNode (levels (vista.node vista.bottom).level vista.denotes) r :=
  Equiv.ofBijective (levelDecode vista valid r) (levelDecode_bijective vista valid r)
@[simp] theorem levelEquiv_val (vista : Vista) (valid : vista.valid = true) (r : ℕ)
    (i : LevelIndex vista r) :
    (levelEquiv vista valid r i).val = decodeNode vista r i.val.val := rfl
theorem childCount_decode (vista : Vista) (valid : vista.valid = true) (weights : Array ℕ)
    (r : ℕ) (old : LevelIndex vista r) :
    Realizability.childCount (levels (vista.node vista.bottom).level vista.denotes)
      (decodedWeight vista weights) r (decodeNode vista r old.val.val) =
      childCount vista weights r old.val.val := by
  unfold Realizability.childCount Realizability.children
  rw [← decodedLevel_eq_levels vista valid]
  exact sum_decoded_children vista valid weights r old.val.val (levelIndex_present vista r old)
theorem leaving_decode (vista : Vista) (valid : vista.valid = true) (weights : Array ℕ)
    (r : ℕ) (old : LevelIndex vista r) :
    Realizability.leaving (levels (vista.node vista.bottom).level vista.denotes)
      (decodedWeight vista weights) r (decodeNode vista r old.val.val) =
      leaving vista weights r old.val.val := by
  unfold Realizability.leaving leaving
  rw [childCount_decode vista valid weights r old,
    decodedWeight_decode vista valid weights r old.val.val (levelIndex_present vista r old)]
  rfl
theorem supply_decode (vista : Vista) (valid : vista.valid = true) (weights : Array ℕ)
    (r : ℕ) (old : LevelIndex vista r) :
    Realizability.supply (levels (vista.node vista.bottom).level vista.denotes)
      (decodedWeight vista weights) r (decodeNode vista r old.val.val) =
      supply vista weights r old.val.val := by
  classical
  unfold Realizability.supply Realizability.children supply
  rw [← decodedLevel_eq_levels vista valid, sum_filter_decodedLevel vista valid,
    decoded_children_filter vista valid r old.val.val (levelIndex_present vista r old)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [degree_decode, decodedWeight_decode vista valid weights (r + 1) i (List.mem_filter.mp hi).1]
  rfl
theorem demand_decode (vista : Vista) (valid : vista.valid = true) (weights : Array ℕ)
    (r : ℕ) (old : LevelIndex vista r) :
    Realizability.demand (levels (vista.node vista.bottom).level vista.denotes)
      (decodedWeight vista weights) r (decodeNode vista r old.val.val) =
      demand vista weights r old.val.val := by
  classical
  unfold Realizability.demand demand
  rw [← decodedLevel_eq_levels vista valid, sum_decodedLevel vista valid]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have data := (mem_levelNodes vista (r + 1) i).mp hi
  rw [red_decode vista valid r old.val.val i old.val.isLt data.1 old.property data.2,
    decodedWeight_decode vista valid weights (r + 1) i hi]
  rfl
theorem hidden_decode (N : ℕ) (vista : Vista) (valid : vista.valid = true) (weights : Array ℕ)
    (r : ℕ) :
    Realizability.hidden N (levels (vista.node vista.bottom).level vista.denotes)
      (decodedWeight vista weights) r = hidden N vista weights r := by
  classical
  unfold Realizability.hidden hidden
  rw [← decodedLevel_eq_levels vista valid, sum_decodedLevel vista valid]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun i hi => decodedWeight_decode vista valid weights (r + 1) i hi
theorem initialCount_decode (vista : Vista) (valid : vista.valid = true) (weights : Array ℕ) (b : Bool) :
    Realizability.initialCount (levels (vista.node vista.bottom).level vista.denotes)
      (decodedWeight vista weights) b = initialCount vista weights b := by
  classical
  have sumForm : Realizability.initialCount (levels (vista.node vista.bottom).level vista.denotes)
      (decodedWeight vista weights) b =
      ∑ H ∈ levels (vista.node vista.bottom).level vista.denotes 0,
        if H = b then decodedWeight vista weights 0 H else 0 := by
    simp only [Realizability.initialCount, Finset.sum_ite_eq']
    exact if_congr Iff.rfl rfl rfl
  rw [sumForm, ← decodedLevel_eq_levels vista valid, sum_decodedLevel vista valid]
  unfold initialCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [decodedWeight_decode vista valid weights 0 i hi]
  simp only [decodeNode, weight]
  split_ifs <;> first | rfl | contradiction
noncomputable def roundEquiv (N : ℕ) (vista : Vista) (valid : vista.valid = true)
    (weights : Array ℕ) (r : ℕ) :
    RoundVertex N vista weights r ≃ Realizability.RoundVertex N
      (levels (vista.node vista.bottom).level vista.denotes) (decodedWeight vista weights) r :=
  Equiv.sumCongr (levelEquiv vista valid (r + 1))
    (Equiv.sumCongr (levelEquiv vista valid r) (finCongr (by
      unfold outsideSize Realizability.outsideSize
      rw [hidden_decode N vista valid weights r])))
theorem roundArc_decode (N : ℕ) (vista : Vista) (valid : vista.valid = true)
    (weights : Array ℕ) (r : ℕ) (x y : RoundVertex N vista weights r) :
    roundArc N vista weights r x y = true ↔
      Realizability.roundArc N (levels (vista.node vista.bottom).level vista.denotes)
        (decodedWeight vista weights) r
          (roundEquiv N vista valid weights r x) (roundEquiv N vista valid weights r y) := by
  rcases x with v | u | j <;> rcases y with w | z | i
  all_goals simp only [roundEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Realizability.roundArc, roundArc, levelEquiv_val, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true]
  · rw [parent_decode_eq_iff vista valid r z.val.val v.val.val
      (levelIndex_present vista r z) (levelIndex_present vista (r + 1) v), degree_decode]
  · rw [red_decode vista valid r u.val.val w.val.val u.val.isLt w.val.isLt u.property w.property]
  · rw [leaving_decode vista valid weights r u, demand_decode vista valid weights r u,
      supply_decode vista valid weights r u]
  · rw [leaving_decode vista valid weights r z]
theorem connected_decode (N : ℕ) (vista : Vista) (valid : vista.valid = true)
    (weights : Array ℕ) (r : ℕ) :
    DirectedCounting.StronglyConnected (fun x y => roundArc N vista weights r x y = true) ↔
    DirectedCounting.StronglyConnected (Realizability.roundArc N
      (levels (vista.node vista.bottom).level vista.denotes) (decodedWeight vista weights) r) :=
  connected_equiv (roundEquiv N vista valid weights r) _ _ (roundArc_decode N vista valid weights r)
end Counting.RealizabilityVerifier
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier
open Counting.Executable Counting.TimingProtocolLocal
theorem Checks.certificate {vista : Vista} {weights : Array ℕ} {ell N : ℕ}
    (checks : Checks vista weights ell N) :
    Realizability.Certificate ell N (vista.node vista.bottom).level vista.denotes
      (decodedWeight vista weights) := by
  have valid := checks.valid
  refine ⟨checks.leaders_positive, checks.order_ge_leaders, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r _ H visible
    rw [← decodedLevel_eq_levels vista valid] at visible
    obtain ⟨i, inside, level, rfl⟩ := (mem_decodedLevel _ _ _).mp visible
    rw [decodedWeight_decode vista valid weights r i ((mem_levelNodes _ _ _).mpr ⟨inside, level⟩)]
    exact checks.positive ⟨i, inside⟩
  · change decodedWeight vista weights (vista.node vista.bottom).level
      (decodeNode vista (vista.node vista.bottom).level vista.bottom) = 1
    rw [decodedWeight_decode vista valid weights _ _
      ((mem_levelNodes _ _ _).mpr ⟨bottom_inside vista valid, rfl⟩)]
    exact checks.bottom_one
  · rw [initialCount_decode vista valid weights true]
    exact checks.initial_leaders
  · rw [initialCount_decode vista valid weights false]
    exact checks.initial_nonleaders
  · intro r _ H visible
    rw [← decodedLevel_eq_levels vista valid] at visible ⊢
    exact decoded_parent_visible vista valid r H visible
  · intro r hr H visible
    rw [← decodedLevel_eq_levels vista valid] at visible
    obtain ⟨i, inside, level, rfl⟩ := (mem_decodedLevel _ _ _).mp visible
    let u : LevelIndex vista r := ⟨⟨i, inside⟩, level⟩
    rw [childCount_decode vista valid weights r u,
      decodedWeight_decode vista valid weights r i (levelIndex_present vista r u)]
    exact checks.refinement r hr u
  · intro r hr full H visible
    rw [hidden_decode N vista valid weights r] at full
    rw [← decodedLevel_eq_levels vista valid] at visible
    obtain ⟨i, inside, level, rfl⟩ := (mem_decodedLevel _ _ _).mp visible
    let u : LevelIndex vista r := ⟨⟨i, inside⟩, level⟩
    rw [supply_decode vista valid weights r u, demand_decode vista valid weights r u]
    exact checks.balance_full r hr full u
  · intro r hr proper H visible noLeaving
    rw [hidden_decode N vista valid weights r] at proper
    rw [← decodedLevel_eq_levels vista valid] at visible
    obtain ⟨i, inside, level, rfl⟩ := (mem_decodedLevel _ _ _).mp visible
    let u : LevelIndex vista r := ⟨⟨i, inside⟩, level⟩
    rw [leaving_decode vista valid weights r u] at noLeaving
    rw [supply_decode vista valid weights r u, demand_decode vista valid weights r u]
    exact checks.balance_no_leaving r hr proper u noLeaving
  · intro r hr many
    exact (connected_decode N vista valid weights r).mp (checks.connected r hr many)
theorem checks_of_certificate (vista : Vista) (valid : vista.valid = true)
    (weights : Array ℕ) (length : weights.size = vista.nodes.size) (ell N : ℕ)
    (cert : Realizability.Certificate ell N (vista.node vista.bottom).level vista.denotes
      (decodedWeight vista weights)) : Checks vista weights ell N := by
  refine ⟨valid, length, cert.leaders_positive, cert.order_ge_leaders, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have positive := cert.positive (vista.node i.val).level (stored_level_le vista valid i)
      _ (stored_history_visible vista valid i.val i.isLt)
    rw [decodedWeight_decode vista valid weights _ i.val
      ((mem_levelNodes _ _ _).mpr ⟨i.isLt, rfl⟩)] at positive
    exact positive
  · have bottom := cert.bottom_one
    change decodedWeight vista weights (vista.node vista.bottom).level
      (decodeNode vista (vista.node vista.bottom).level vista.bottom) = 1 at bottom
    rw [decodedWeight_decode vista valid weights _ vista.bottom
      ((mem_levelNodes _ _ _).mpr ⟨bottom_inside vista valid, rfl⟩)] at bottom
    exact bottom
  · simpa only [initialCount_decode vista valid weights true] using cert.initial_leaders
  · simpa only [initialCount_decode vista valid weights false] using cert.initial_nonleaders
  · intro r hr u
    have h := cert.refinement r hr _ (levelDecode vista valid r u).property
    simpa only [weight, levelDecode, childCount_decode vista valid weights r u,
      decodedWeight_decode vista valid weights r u.val.val (levelIndex_present vista r u)] using h
  · intro r hr full u
    have full' : Realizability.hidden N (levels (vista.node vista.bottom).level vista.denotes)
        (decodedWeight vista weights) r = 0 := by rw [hidden_decode N vista valid weights r, full]
    have h := cert.balance_full r hr full' _ (levelDecode vista valid r u).property
    simpa only [levelDecode, supply_decode vista valid weights r u,
      demand_decode vista valid weights r u] using h
  · intro r hr proper u noLeaving
    have proper' : 0 < Realizability.hidden N (levels (vista.node vista.bottom).level vista.denotes)
        (decodedWeight vista weights) r := by rw [hidden_decode N vista valid weights r]; exact proper
    have noLeaving' : Realizability.leaving (levels (vista.node vista.bottom).level vista.denotes)
        (decodedWeight vista weights) r (decodeNode vista r u.val.val) = 0 := by
      rw [leaving_decode vista valid weights r u, noLeaving]
    have h := cert.balance_no_leaving r hr proper' _ (levelDecode vista valid r u).property noLeaving'
    simpa only [levelDecode, supply_decode vista valid weights r u, demand_decode vista valid weights r u] using h
  · intro r hr many
    exact (connected_decode N vista valid weights r).mpr (cert.connected r hr many)
theorem verify_iff_certificate (vista : Vista) (weights : Array ℕ) (ell N : ℕ) :
    verify vista weights ell N = true ↔ vista.valid = true ∧ weights.size = vista.nodes.size ∧
      Realizability.Certificate ell N (vista.node vista.bottom).level vista.denotes
        (decodedWeight vista weights) := by
  rw [verify_iff_checks]
  exact ⟨fun checks => ⟨checks.valid, checks.length, checks.certificate⟩,
    fun ⟨valid, length, cert⟩ => checks_of_certificate vista valid weights length ell N cert⟩
end Counting.RealizabilityVerifier
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open Counting.TimingProtocolLocal Counting.Executable
def CountsAgree (visible : Levels) (k l : Counts) : Prop :=
  ∀ r H, H ∈ visible r → k r H = l r H
theorem childCount_congr {visible : Levels} {k l : Counts} (agree : CountsAgree visible k l)
    (r : ℕ) (u : Counting.FullHistory r) : childCount visible k r u = childCount visible l r u := by
  apply Finset.sum_congr rfl
  intro v hv
  exact agree (r + 1) v (Finset.mem_filter.mp hv).1
theorem supply_congr {visible : Levels} {k l : Counts} (agree : CountsAgree visible k l)
    (r : ℕ) (u : Counting.FullHistory r) : supply visible k r u = supply visible l r u := by
  apply Finset.sum_congr rfl
  intro v hv
  rw [agree (r + 1) v (Finset.mem_filter.mp hv).1]
theorem demand_congr {visible : Levels} {k l : Counts} (agree : CountsAgree visible k l)
    (r : ℕ) (u : Counting.FullHistory r) : demand visible k r u = demand visible l r u := by
  apply Finset.sum_congr rfl
  intro v hv
  rw [agree (r + 1) v hv]
theorem hidden_congr {visible : Levels} {k l : Counts} (agree : CountsAgree visible k l)
    (N r : ℕ) : hidden N visible k r = hidden N visible l r := by
  unfold hidden
  congr 1
  exact Finset.sum_congr rfl (fun v hv => agree (r + 1) v hv)
theorem leaving_congr {visible : Levels} {k l : Counts} (agree : CountsAgree visible k l)
    (r : ℕ) (u : Counting.FullHistory r) (visibleU : u ∈ visible r) :
    leaving visible k r u = leaving visible l r u := by
  unfold leaving
  rw [agree r u visibleU, childCount_congr agree]
theorem initialCount_congr {visible : Levels} {k l : Counts} (agree : CountsAgree visible k l)
    (b : Bool) : initialCount visible k b = initialCount visible l b := by
  unfold initialCount
  split_ifs with present
  · exact agree 0 b present
  · rfl
noncomputable def roundCountsEquiv {visible : Levels} {k l : Counts}
    (agree : CountsAgree visible k l) (N r : ℕ) :
    RoundVertex N visible k r ≃ RoundVertex N visible l r :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (finCongr (by
    unfold outsideSize
    rw [hidden_congr agree])))
theorem roundArc_counts_iff {visible : Levels} {k l : Counts}
    (agree : CountsAgree visible k l) (N r : ℕ) (x y : RoundVertex N visible k r) :
    roundArc N visible k r x y ↔
      roundArc N visible l r (roundCountsEquiv agree N r x) (roundCountsEquiv agree N r y) := by
  rcases x with v | u | j <;> rcases y with w | z | i
  all_goals simp only [roundCountsEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.refl_apply, roundArc]
  · rw [leaving_congr agree r u.val u.property, demand_congr agree, supply_congr agree]
  · rw [leaving_congr agree r z.val z.property]
theorem Certificate.congr_counts {ell N t : ℕ} {H : Counting.FullHistory t} {k l : Counts}
    (cert : Certificate ell N t H k) (agree : CountsAgree (levels t H) k l) :
    Certificate ell N t H l := by
  refine ⟨cert.leaders_positive, cert.order_ge_leaders, ?_, ?_, ?_, ?_, cert.parent_visible,
    ?_, ?_, ?_, ?_⟩
  · intro r hr v hv
    rw [← agree r v hv]
    exact cert.positive r hr v hv
  · rw [← agree t H (by simp [levels_self])]
    exact cert.bottom_one
  · rw [← initialCount_congr agree]
    exact cert.initial_leaders
  · rw [← initialCount_congr agree]
    exact cert.initial_nonleaders
  · intro r hr u hu
    rw [← childCount_congr agree, ← agree r u hu]
    exact cert.refinement r hr u hu
  · intro r hr full u hu
    rw [← hidden_congr agree] at full
    rw [← supply_congr agree, ← demand_congr agree]
    exact cert.balance_full r hr full u hu
  · intro r hr proper u hu noLeaving
    rw [← hidden_congr agree] at proper
    rw [← leaving_congr agree r u hu] at noLeaving
    rw [← supply_congr agree, ← demand_congr agree]
    exact cert.balance_no_leaving r hr proper u hu noLeaving
  · intro r hr many
    exact (RealizabilityVerifier.connected_equiv (roundCountsEquiv agree N r) _ _
      (roundArc_counts_iff agree N r)).mp (cert.connected r hr many)
end Counting.Realizability
end
section
namespace Counting.BalancedVertex
open DirectedCounting Relation
abbrev Reach {V : Type*} (r : V → V → Prop) := ReflTransGen r
theorem component_path {V : Type*} {r : V → V → Prop} {s t : V}
    (path : Reach r s t) (back : Reach r t s) :
    Reach (fun u v => r u v ∧ u ≠ t ∧ Reach r t u ∧ Reach r v t) s t := by
  classical
  induction path using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head u v edge rest ih =>
      by_cases hu : u = t
      · subst u; exact .refl
      · exact ReflTransGen.head ⟨edge, hu, back, rest⟩ (ih (back.tail edge))
noncomputable def predecessors {V : Type*} [Fintype V] (r : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => Reach r u v)
noncomputable def successors {V : Type*} [Fintype V] (r : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => Reach r v u)
theorem exists_source {V : Type*} [Fintype V] [Nonempty V] (r : V → V → Prop) :
    ∃ b, ∀ a, Reach r a b → Reach r b a := by
  classical
  obtain ⟨b, _, minimal⟩ := Finset.exists_min_image Finset.univ
    (fun v => (predecessors r v).card) Finset.univ_nonempty
  refine ⟨b, fun a hab => ?_⟩
  by_contra hba
  have sub : predecessors r a ⊆ predecessors r b := by
    intro v hv
    simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.trans hab
  have ne : predecessors r a ≠ predecessors r b := by
    intro heq
    have hb : b ∈ predecessors r b := by simp [predecessors, ReflTransGen.refl]
    rw [← heq] at hb
    exact hba (by simpa [predecessors] using hb)
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
  have lower := minimal a (Finset.mem_univ a)
  omega
theorem exists_source_sink {V : Type*} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (notConnected : ¬ StronglyConnected r) :
    ∃ b c,
      (∀ a, Reach r a b → Reach r b a) ∧
      (∀ d, Reach r c d → Reach r d c) ∧ ¬ Reach r c b := by
  classical
  obtain ⟨b, source⟩ := exists_source r
  let outside := Finset.univ.filter (fun c => ¬ Reach r c b)
  have nonempty : outside.Nonempty := by
    by_contra hn
    have hall : ∀ c, Reach r c b := by
      intro c
      by_contra hc
      exact hn ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
    exact notConnected (fun x y => (hall x).trans (source y (hall y)))
  obtain ⟨c, hc, minimal⟩ := Finset.exists_min_image outside
    (fun v => (successors r v).card) nonempty
  have notcb : ¬ Reach r c b := (Finset.mem_filter.mp hc).2
  refine ⟨b, c, source, ?_, notcb⟩
  intro d hcd
  by_contra hdc
  have hd : d ∈ outside := Finset.mem_filter.mpr
    ⟨Finset.mem_univ d, fun hdb => notcb (hcd.trans hdb)⟩
  have sub : successors r d ⊆ successors r c := by
    intro v hv
    simp only [successors, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hcd.trans hv
  have ne : successors r d ≠ successors r c := by
    intro heq
    have hc' : c ∈ successors r c := by simp [successors, ReflTransGen.refl]
    rw [← heq] at hc'
    exact hdc (by simpa [successors] using hc')
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
  have lower := minimal d hd
  omega
variable {V I : Type*}
def hub (base : V → V → Prop) (source target : I → V) : Option V → Option V → Prop
  | none, none => False
  | some x, none => ∃ i, source i = x
  | none, some y => ∃ i, target i = y
  | some x, some y => base x y
def shortcut (base : V → V → Prop) (source target : I → V)
    (pairing : Equiv.Perm I) (x y : V) : Prop :=
  base x y ∨ ∃ i, source i = x ∧ target (pairing i) = y
theorem hub_path_out (base : V → V → Prop) (source target : I → V)
    {b : V} (path : Reach (hub base source target) none (some b)) :
    ∃ i, Reach base (target i) b := by
  have aux : ∀ endpoint, Reach (hub base source target) none endpoint →
      match endpoint with | none => True | some v => ∃ i, Reach base (target i) v := by
    intro endpoint hp
    induction hp with
    | refl => trivial
    | @tail u v _ edge ih =>
      cases v with
      | none => trivial
      | some v =>
        cases u with
        | none => obtain ⟨i, rfl⟩ := edge; exact ⟨i, .refl⟩
        | some u => obtain ⟨i, hi⟩ := ih; exact ⟨i, hi.tail edge⟩
  exact aux _ path
theorem hub_path_in (base : V → V → Prop) (source target : I → V)
    {c : V} (path : Reach (hub base source target) (some c) none) :
    ∃ i, Reach base c (source i) := by
  have aux : ∀ start, Reach (hub base source target) start none →
      match start with | none => True | some v => ∃ i, Reach base v (source i) := by
    intro start hp
    induction hp using ReflTransGen.head_induction_on with
    | refl => trivial
    | @head u v edge _ ih =>
      cases u with
      | none => trivial
      | some u =>
        cases v with
        | none => obtain ⟨i, rfl⟩ := edge; exact ⟨i, .refl⟩
        | some v => obtain ⟨i, hi⟩ := ih; exact ⟨i, ReflTransGen.head edge hi⟩
  exact aux _ path
theorem base_reach_shortcut (base : V → V → Prop) (source target : I → V)
    (pairing : Equiv.Perm I) {a b : V} (path : Reach base a b) :
    Reach (shortcut base source target pairing) a b := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (Or.inl edge)
theorem reach_lift {r s : V → V → Prop}
    (lift : ∀ x y, r x y → Reach s x y) {a b : V} (path : Reach r a b) :
    Reach s a b := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.trans (lift _ _ edge)
theorem switch_indices [Fintype V] [Nonempty V]
    (base : V → V → Prop) (source target : I → V) (pairing : Equiv.Perm I)
    (connected : StronglyConnected (hub base source target))
    (disconnected : ¬ StronglyConnected (shortcut base source target pairing)) :
    ∃ i j,
      Reach (shortcut base source target pairing) (target (pairing i)) (source i) ∧
      Reach (shortcut base source target pairing) (target (pairing j)) (source j) ∧
      ¬ Reach (shortcut base source target pairing) (source j) (target (pairing i)) := by
  obtain ⟨b, c, sourceComponent, sinkComponent, notcb⟩ :=
    exists_source_sink _ disconnected
  obtain ⟨k, hkb⟩ := hub_path_out base source target (connected none (some b))
  obtain ⟨j, hcj⟩ := hub_path_in base source target (connected (some c) none)
  let i := pairing.symm k
  have hik : pairing i = k := pairing.apply_symm_apply k
  have e₁ : shortcut base source target pairing (source i) (target (pairing i)) :=
    Or.inr ⟨i, rfl, rfl⟩
  have e₂ : shortcut base source target pairing (source j) (target (pairing j)) :=
    Or.inr ⟨j, rfl, rfl⟩
  have hib : Reach (shortcut base source target pairing) (target (pairing i)) b := by
    rw [hik]
    exact base_reach_shortcut base source target pairing hkb
  have hcj' := base_reach_shortcut base source target pairing hcj
  refine ⟨i, j, hib.trans (sourceComponent _ (ReflTransGen.head e₁ hib)),
    (sinkComponent _ (hcj'.tail e₂)).trans hcj', ?_⟩
  exact fun h => notcb (hcj'.trans (h.trans hib))
theorem switch_improves [DecidableEq I]
    (base : V → V → Prop) (source target : I → V) (pairing : Equiv.Perm I)
    (i j : I)
    (back₁ : Reach (shortcut base source target pairing) (target (pairing i)) (source i))
    (back₂ : Reach (shortcut base source target pairing) (target (pairing j)) (source j))
    (separate : ¬ Reach (shortcut base source target pairing) (source j) (target (pairing i))) :
    (∀ x y, Reach (shortcut base source target pairing) x y →
      Reach (shortcut base source target ((Equiv.swap i j).trans pairing)) x y) ∧
    Reach (shortcut base source target ((Equiv.swap i j).trans pairing))
      (source j) (target (pairing i)) := by
  let r := shortcut base source target pairing
  let s := shortcut base source target ((Equiv.swap i j).trans pairing)
  have e₁ : r (source i) (target (pairing i)) := Or.inr ⟨i, rfl, rfl⟩
  have e₂ : r (source j) (target (pairing j)) := Or.inr ⟨j, rfl, rfl⟩
  have new₁ : s (source i) (target (pairing j)) := by
    exact Or.inr ⟨i, rfl, by simp⟩
  have new₂ : s (source j) (target (pairing i)) := by
    exact Or.inr ⟨j, rfl, by simp⟩
  have survives : ∀ u v, r u v → u ≠ source i → u ≠ source j → s u v := by
    intro u v edge hi hj
    rcases edge with hbase | ⟨k, hku, hkv⟩
    · exact Or.inl hbase
    · have hki : k ≠ i := by intro h; subst k; exact hi hku.symm
      have hkj : k ≠ j := by intro h; subst k; exact hj hku.symm
      exact Or.inr ⟨k, hku, by simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hkv⟩
  have return₁ : Reach s (target (pairing i)) (source i) := by
    apply reach_lift (r := fun u v => r u v ∧ u ≠ source i ∧
      Reach r (source i) u ∧ Reach r v (source i)) _ (component_path back₁ (.single e₁))
    intro u v ⟨edge, hi, _, hv⟩
    apply ReflTransGen.single (survives u v edge hi ?_)
    intro h
    subst u
    exact separate ((ReflTransGen.head edge hv).tail e₁)
  have return₂ : Reach s (target (pairing j)) (source j) := by
    apply reach_lift (r := fun u v => r u v ∧ u ≠ source j ∧
      Reach r (source j) u ∧ Reach r v (source j)) _ (component_path back₂ (.single e₂))
    intro u v ⟨edge, hj, hu, _⟩
    apply ReflTransGen.single (survives u v edge ?_ hj)
    intro h
    subst u
    exact separate (hu.tail e₁)
  have replacement₁ : Reach s (source i) (target (pairing i)) :=
    (ReflTransGen.head new₁ return₂).tail new₂
  have replacement₂ : Reach s (source j) (target (pairing j)) :=
    (ReflTransGen.head new₂ return₁).tail new₁
  refine ⟨?_, .single new₂⟩
  intro x y path
  refine reach_lift (r := r) (s := s) ?_ path
  intro u v edge
  rcases edge with hbase | ⟨k, rfl, rfl⟩
  · exact .single (Or.inl hbase)
  · by_cases hi : k = i
    · subst k; exact replacement₁
    · by_cases hj : k = j
      · subst k; exact replacement₂
      · exact .single (Or.inr ⟨k, rfl, by simp [Equiv.swap_apply_of_ne_of_ne hi hj]⟩)
noncomputable def reachablePairs [Fintype V] (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun xy => Reach r xy.1 xy.2)
theorem exists_connected_pairing [Fintype V] [Nonempty V] [Fintype I]
    (base : V → V → Prop) (source target : I → V)
    (connected : StronglyConnected (hub base source target)) :
    ∃ pairing : Equiv.Perm I, StronglyConnected (shortcut base source target pairing) := by
  classical
  obtain ⟨pairing, _, maximal⟩ := Finset.exists_max_image Finset.univ
    (fun p : Equiv.Perm I => (reachablePairs (shortcut base source target p)).card)
    Finset.univ_nonempty
  refine ⟨pairing, ?_⟩
  by_contra disconnected
  obtain ⟨i, j, back₁, back₂, separate⟩ :=
    switch_indices base source target pairing connected disconnected
  obtain ⟨preserves, newPath⟩ := switch_improves base source target pairing i j back₁ back₂ separate
  let newPairing := (Equiv.swap i j).trans pairing
  have sub : reachablePairs (shortcut base source target pairing) ⊆
      reachablePairs (shortcut base source target newPairing) := by
    intro xy hxy
    simp only [reachablePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    exact preserves _ _ hxy
  have ne : reachablePairs (shortcut base source target pairing) ≠
      reachablePairs (shortcut base source target newPairing) := by
    intro heq
    have hnew : (source j, target (pairing i)) ∈
        reachablePairs (shortcut base source target newPairing) := by
      simpa [reachablePairs, newPairing] using newPath
    rw [← heq] at hnew
    exact separate (by simpa [reachablePairs] using hnew)
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
  have upper := maximal newPairing (Finset.mem_univ newPairing)
  omega
abbrev Incoming (D : Option V → Option V → Nat) := Σ v : V, Fin (D (some v) none)
abbrev Outgoing (D : Option V → Option V → Nat) := Σ v : V, Fin (D none (some v))
noncomputable def eliminate [Fintype V] (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (x y : V) : Nat := by
  classical
  exact D (some x) (some y) +
    (Finset.univ.filter (fun i : Incoming D => i.1 = x ∧ (matching i).1 = y)).card
theorem eliminate_positive_iff [Fintype V] (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (x y : V) :
    0 < eliminate D matching x y ↔
      0 < D (some x) (some y) ∨ ∃ i : Incoming D, i.1 = x ∧ (matching i).1 = y := by
  classical
  simp [eliminate, Finset.card_pos, Finset.Nonempty]
theorem eliminate_balanced_vertex [Fintype V] [Nonempty V]
    (D : Option V → Option V → Nat)
    (loopless : D none none = 0)
    (balanced : ∑ v : V, D (some v) none = ∑ v : V, D none (some v))
    (connected : StronglyConnected (fun u v => 0 < D u v)) :
    ∃ matching : Incoming D ≃ Outgoing D,
      StronglyConnected (fun x y => 0 < eliminate D matching x y) := by
  classical
  have cards : Fintype.card (Incoming D) = Fintype.card (Outgoing D) := by
    simpa [Incoming, Outgoing, Fintype.card_sigma] using balanced
  let initial : Incoming D ≃ Outgoing D := Fintype.equivOfCardEq cards
  let source : Incoming D → V := Sigma.fst
  let target : Incoming D → V := fun i => (initial i).1
  let base : V → V → Prop := fun x y => 0 < D (some x) (some y)
  have hub_iff : ∀ u v, hub base source target u v ↔ 0 < D u v := by
    intro u v
    cases u with
    | none =>
      cases v with
      | none => simp [hub, loopless]
      | some y =>
        constructor
        · rintro ⟨i, hi⟩
          have h : 0 < D none (some (initial i).1) := Nat.zero_lt_of_lt (initial i).2.isLt
          change (initial i).1 = y at hi
          rw [hi] at h
          omega
        · intro hy
          let o : Outgoing D := ⟨y, ⟨0, hy⟩⟩
          exact ⟨initial.symm o, by simp [target, o]⟩
    | some x =>
      cases v with
      | none =>
        constructor
        · rintro ⟨i, hi⟩
          have h : 0 < D (some i.1) none := Nat.zero_lt_of_lt i.2.isLt
          change i.1 = x at hi
          rw [hi] at h
          omega
        · intro hx
          exact ⟨⟨x, ⟨0, hx⟩⟩, rfl⟩
      | some y => rfl
  have hubConnected : StronglyConnected (hub base source target) := by
    intro u v
    exact reach_lift (fun x y edge => .single ((hub_iff x y).mpr edge)) (connected u v)
  obtain ⟨pairing, hp⟩ := exists_connected_pairing base source target hubConnected
  refine ⟨pairing.trans initial, fun x y => ?_⟩
  apply reach_lift (r := shortcut base source target pairing) _ (hp x y)
  intro u v edge
  apply ReflTransGen.single
  rw [eliminate_positive_iff]
  exact edge
def vertexGraph {T : Type*} (D : T → T → Nat) (z : T) :
    Option {v : T // v ≠ z} → Option {v : T // v ≠ z} → Nat
  | none, none => D z z
  | some x, none => D x z
  | none, some y => D z y
  | some x, some y => D x y
theorem eliminate_at_vertex {T : Type*} [Fintype T] [DecidableEq T]
    (D : T → T → Nat) (z : T)
    (other : ∃ v, v ≠ z) (loopless : D z z = 0)
    (balanced : ∑ v : T, D v z = ∑ v : T, D z v)
    (connected : StronglyConnected (fun u v => 0 < D u v)) :
    ∃ matching : Incoming (vertexGraph D z) ≃ Outgoing (vertexGraph D z),
      StronglyConnected (fun x y => 0 < eliminate (vertexGraph D z) matching x y) := by
  classical
  letI : Nonempty {v : T // v ≠ z} := by
    obtain ⟨v, hv⟩ := other
    exact ⟨⟨v, hv⟩⟩
  have balance : ∑ v : {v : T // v ≠ z}, D v z =
      ∑ v : {v : T // v ≠ z}, D z v := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun v => D v z) z,
      Fintype.sum_eq_add_sum_subtype_ne (fun v => D z v) z] at balanced
    exact Nat.add_left_cancel balanced
  let e := Equiv.optionSubtypeNe z
  have graph_eq : ∀ u v, vertexGraph D z u v = D (e u) (e v) := by
    intro u v
    cases u <;> cases v <;> rfl
  have mapped : ∀ a b, Reach (fun u v => 0 < D u v) a b →
      Reach (fun u v => 0 < vertexGraph D z u v) (e.symm a) (e.symm b) := by
    intro a b path
    induction path with
    | refl => exact .refl
    | @tail u v _ edge ih =>
      apply ih.tail
      simpa [graph_eq] using edge
  apply eliminate_balanced_vertex (vertexGraph D z) loopless balance
  intro u v
  simpa using mapped (e u) (e v) (connected (e u) (e v))
end Counting.BalancedVertex
end
section
namespace Counting.BalancedVertex
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem incoming_fiber_card (D : Option V → Option V → Nat) (x : V) :
    (Finset.univ.filter (fun i : Incoming D => i.1 = x)).card = D (some x) none := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ i : (Σ v : V, Fin (D (some v) none)), if i.1 = x then 1 else 0) = _
  rw [Fintype.sum_sigma]
  simp [apply_ite]
theorem outgoing_fiber_card (D : Option V → Option V → Nat) (y : V) :
    (Finset.univ.filter (fun o : Outgoing D => o.1 = y)).card = D none (some y) := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ o : (Σ v : V, Fin (D none (some v))), if o.1 = y then 1 else 0) = _
  rw [Fintype.sum_sigma]
  simp [apply_ite]
theorem paired_outgoing_fiber_card (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (y : V) :
    (Finset.univ.filter (fun i : Incoming D => (matching i).1 = y)).card = D none (some y) := by
  classical
  rw [← outgoing_fiber_card D y]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact matching.sum_comp (fun o => if o.1 = y then 1 else 0)
theorem shortcut_row_sum (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (x : V) :
    (∑ y : V, (Finset.univ.filter (fun i : Incoming D => i.1 = x ∧ (matching i).1 = y)).card) =
      D (some x) none := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun i : Incoming D => i.1 = x)) Finset.univ (fun i => (matching i).1)
  simpa only [Finset.filter_filter, Finset.mem_univ,
    Finset.filter_true, and_true, incoming_fiber_card] using h
theorem shortcut_column_sum (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (y : V) :
    (∑ x : V, (Finset.univ.filter (fun i : Incoming D => i.1 = x ∧ (matching i).1 = y)).card) =
      D none (some y) := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ.filter (fun i : Incoming D => (matching i).1 = y)) Finset.univ (fun i => i.1)
  simpa only [Finset.filter_filter, Finset.mem_univ,
    Finset.filter_true, and_comm, true_and, paired_outgoing_fiber_card] using h
theorem eliminate_outdegree (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (x : V) :
    (∑ y : V, eliminate D matching x y) = ∑ y : Option V, D (some x) y := by
  classical
  simp only [eliminate, Finset.sum_add_distrib, Fintype.sum_option]
  calc
    _ = (∑ y : V, D (some x) (some y)) + D (some x) none := by
      congr 1
      convert shortcut_row_sum D matching x using 1
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      ext i
      simp
    _ = _ := Nat.add_comm _ _
theorem eliminate_indegree (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (y : V) :
    (∑ x : V, eliminate D matching x y) = ∑ x : Option V, D x (some y) := by
  classical
  simp only [eliminate, Finset.sum_add_distrib, Fintype.sum_option]
  calc
    _ = (∑ x : V, D (some x) (some y)) + D none (some y) := by
      congr 1
      convert shortcut_column_sum D matching y using 1
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      ext i
      simp
    _ = _ := Nat.add_comm _ _
end Counting.BalancedVertex
end
section
namespace Counting.CountAllocation
abbrev Slots {C : Type*} (count : C → Nat) := Σ c : C, Fin (count c)
theorem exists_embedding_by_color {I C : Type*} [Fintype I] [DecidableEq C]
    (color : I → C) (capacity : C → Nat)
    (bound : ∀ c, Fintype.card {i : I // color i = c} ≤ capacity c) :
    ∃ e : I ↪ Slots capacity, ∀ i, (e i).1 = color i := by
  classical
  let within (c : C) : {i : I // color i = c} ↪ Fin (capacity c) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using bound c))
  let e : I ↪ Slots capacity := (Equiv.sigmaFiberEquiv color).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl C) within)
  exact ⟨e, fun _ => rfl⟩
theorem slots_fiber_card {C D : Type*} [Fintype D] [DecidableEq C]
    (parent : D → C) (count : D → Nat) (c : C) :
    Fintype.card {i : Slots count // parent i.1 = c} =
      ∑ d ∈ Finset.univ.filter (fun d => parent d = c), count d := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ i : (Σ d : D, Fin (count d)), if parent i.1 = c then 1 else 0) = _
  rw [Fintype.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : parent d = c <;> simp [hd]
theorem exists_refinement {C D : Type*} [Fintype D] [DecidableEq C]
    (parent : D → C) (oldCount : C → Nat) (newCount : D → Nat)
    (bound : ∀ c, (∑ d ∈ Finset.univ.filter (fun d => parent d = c), newCount d) ≤ oldCount c) :
    ∃ e : Slots newCount ↪ Slots oldCount, ∀ i, (e i).1 = parent i.1 := by
  apply exists_embedding_by_color (fun i : Slots newCount => parent i.1) oldCount
  intro c
  rw [slots_fiber_card]
  exact bound c
section Nested
variable {Node : Nat → Type*} [∀ r, Fintype (Node r)] [∀ r, DecidableEq (Node r)]
variable (parent : ∀ r, Node (r + 1) → Node r) (count : ∀ r, Node r → Nat)
variable (bound : ∀ r c,
  (∑ d ∈ Finset.univ.filter (fun d => parent r d = c), count (r + 1) d) ≤ count r c)
noncomputable def refinement (r : Nat) : Slots (count (r + 1)) ↪ Slots (count r) :=
  Classical.choose (exists_refinement (parent r) (count r) (count (r + 1)) (bound r))
theorem refinement_parent (r : Nat) (i : Slots (count (r + 1))) :
    (refinement parent count bound r i).1 = parent r i.1 :=
  Classical.choose_spec (exists_refinement (parent r) (count r) (count (r + 1)) (bound r)) i
noncomputable def allocation {A : Type*} (initial : Slots (count 0) ↪ A) :
    (r : Nat) → Slots (count r) ↪ A
  | 0 => initial
  | r + 1 => (refinement parent count bound r).trans (allocation initial r)
@[simp] theorem allocation_succ {A : Type*} (initial : Slots (count 0) ↪ A)
    (r : Nat) (i : Slots (count (r + 1))) :
    allocation parent count bound initial (r + 1) i =
      allocation parent count bound initial r (refinement parent count bound r i) := rfl
noncomputable def selected {A : Type*} (initial : Slots (count 0) ↪ A) (r : Nat) : Finset A := by
  classical
  exact Finset.univ.image (allocation parent count bound initial r)
noncomputable def group {A : Type*} (initial : Slots (count 0) ↪ A)
    (r : Nat) (c : Node r) : Finset A := by
  classical
  exact Finset.univ.image (fun j : Fin (count r c) => allocation parent count bound initial r ⟨c, j⟩)
theorem group_card {A : Type*} (initial : Slots (count 0) ↪ A) (r : Nat) (c : Node r) :
    (group parent count bound initial r c).card = count r c := by
  classical
  rw [group, Finset.card_image_of_injective]
  · simp
  · exact (allocation parent count bound initial r).injective.comp (Function.Embedding.sigmaMk c).injective
theorem selected_card {A : Type*} (initial : Slots (count 0) ↪ A) (r : Nat) :
    (selected parent count bound initial r).card = ∑ c : Node r, count r c := by
  classical
  rw [selected, Finset.card_image_of_injective _ (allocation parent count bound initial r).injective]
  simp [Slots, Fintype.card_sigma]
theorem group_subset_selected {A : Type*} (initial : Slots (count 0) ↪ A)
    (r : Nat) (c : Node r) : group parent count bound initial r c ⊆ selected parent count bound initial r := by
  classical
  intro a ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨⟨c, j⟩, Finset.mem_univ _, rfl⟩
theorem groups_disjoint {A : Type*} (initial : Slots (count 0) ↪ A)
    (r : Nat) {c d : Node r} (different : c ≠ d) :
    Disjoint (group parent count bound initial r c) (group parent count bound initial r d) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
  have eq := (allocation parent count bound initial r).injective (hi.trans hj.symm)
  exact different (congrArg Sigma.fst eq)
theorem selected_nested {A : Type*} (initial : Slots (count 0) ↪ A) (r : Nat) :
    selected parent count bound initial (r + 1) ⊆ selected parent count bound initial r := by
  classical
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨refinement parent count bound r i, Finset.mem_univ _, rfl⟩
theorem group_subset_parent {A : Type*} (initial : Slots (count 0) ↪ A)
    (r : Nat) (c : Node (r + 1)) :
    group parent count bound initial (r + 1) c ⊆ group parent count bound initial r (parent r c) := by
  classical
  intro a ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
  let old := refinement parent count bound r ⟨c, j⟩
  have ho : old.1 = parent r c := refinement_parent parent count bound r ⟨c, j⟩
  let index : Fin (count r (parent r c)) := ho ▸ old.2
  refine Finset.mem_image.mpr ⟨index, Finset.mem_univ _, ?_⟩
  rw [allocation_succ]
  apply congrArg (allocation parent count bound initial r)
  have transport : ∀ (x y : Node r) (eq : x = y) (i : Fin (count r x)),
      (⟨y, eq ▸ i⟩ : Slots (count r)) = ⟨x, i⟩ := by
    intro x y eq i
    cases eq
    rfl
  exact transport _ _ ho old.2
theorem allocation_label {A B : Type*} (initial : Slots (count 0) ↪ A)
    (label : ∀ r, Node r → B) (agentLabel : A → B)
    (parentLabel : ∀ r c, label r (parent r c) = label (r + 1) c)
    (initialLabel : ∀ i, agentLabel (initial i) = label 0 i.1) :
    ∀ r i, agentLabel (allocation parent count bound initial r i) = label r i.1 := by
  intro r
  induction r with
  | zero => exact initialLabel
  | succ r ih =>
      intro i
      rw [allocation_succ, ih, refinement_parent]
      exact parentLabel r i.1
theorem selected_eq_union_groups {A : Type*} [DecidableEq A] (initial : Slots (count 0) ↪ A) (r : Nat) :
    selected parent count bound initial r = Finset.univ.biUnion (group parent count bound initial r) := by
  classical
  ext a
  simp only [selected, group, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨c, j⟩, h⟩
    exact ⟨c, ⟨j, h⟩⟩
  · rintro ⟨c, j, h⟩
    exact ⟨⟨c, j⟩, h⟩
end Nested
abbrev Population (N ell : Nat) := Slots (fun b : Bool => if b then ell else N - ell)
def populationLeader (N ell : Nat) (a : Population N ell) : Bool := a.1
theorem population_card (N ell : Nat) (feasible : ell ≤ N) :
    Fintype.card (Population N ell) = N := by
  simp [Population, Slots, Fintype.card_sigma]
  omega
theorem population_leaders (N ell : Nat) : leaderCount (populationLeader N ell) = ell := by
  unfold leaderCount populationLeader
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ i : (Σ b : Bool, Fin (if b then ell else N - ell)), if i.1 = true then 1 else 0) = ell
  rw [Fintype.sum_sigma]
  simp [apply_ite]
theorem exists_initial_allocation {C : Type*} [Fintype C]
    (count : C → Nat) (label : C → Bool) (N ell : Nat)
    (leaders : (∑ c ∈ Finset.univ.filter (fun c => label c = true), count c) ≤ ell)
    (ordinary : (∑ c ∈ Finset.univ.filter (fun c => label c = false), count c) ≤ N - ell) :
    ∃ initial : Slots count ↪ Population N ell,
      ∀ i, populationLeader N ell (initial i) = label i.1 := by
  apply exists_embedding_by_color (fun i : Slots count => label i.1)
    (fun b : Bool => if b then ell else N - ell)
  intro b
  rw [slots_fiber_card]
  cases b
  · exact ordinary
  · exact leaders
end Counting.CountAllocation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
variable {ell N t : ℕ} {H : FullHistory t} {k : Counts}
noncomputable def Certificate.nodeParent (cert : Certificate ell N t H k) (r : ℕ)
    (v : VisibleNode (levels t H) (r + 1)) : VisibleNode (levels t H) r :=
  ⟨parent r v.val, by
    by_cases hr : r < t
    · exact cert.parent_visible r hr v.val v.property
    · have hv := v.property
      simp [levels, show ¬ r + 1 ≤ t by omega] at hv⟩
theorem Certificate.nodeParent_val (cert : Certificate ell N t H k) (r : ℕ)
    (v : VisibleNode (levels t H) (r + 1)) :
    (cert.nodeParent r v).val = parent r v.val := rfl
theorem Certificate.allocation_bound (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) :
    (∑ v ∈ Finset.univ.filter (fun v => cert.nodeParent r v = u), k (r + 1) v.val) ≤ k r u.val := by
  classical
  have sum_eq : (∑ v ∈ Finset.univ.filter (fun v => cert.nodeParent r v = u), k (r + 1) v.val) =
      childCount (levels t H) k r u.val := by
    simp only [childCount, children, Finset.sum_filter]
    change (∑ v : VisibleNode (levels t H) (r + 1),
      if cert.nodeParent r v = u then k (r + 1) v.val else 0) = _
    simp only [Subtype.ext_iff, Certificate.nodeParent_val]
    exact Finset.sum_coe_sort (levels t H (r + 1)) (fun v => if parent r v = u.val then k (r + 1) v else 0)
  rw [sum_eq]
  by_cases hr : r < t
  · exact cert.refinement r hr u.val u.property
  · have empty : levels t H (r + 1) = ∅ := by simp [levels, show ¬ r + 1 ≤ t by omega]
    simp [childCount, children, empty]
theorem initial_sum_eq (b : Bool) :
    (∑ u ∈ Finset.univ.filter (fun u : VisibleNode (levels t H) 0 => u.val = b), k 0 u.val) =
      initialCount (levels t H) k b := by
  classical
  simp only [Finset.sum_filter, initialCount]
  change (∑ u : VisibleNode (levels t H) 0, if u.val = b then k 0 u.val else 0) = _
  convert (Finset.sum_coe_sort (levels t H 0) (fun u => if u = (b : FullHistory 0) then k 0 u else 0)).trans
    (Finset.sum_ite_eq' (levels t H 0) b (k 0)) using 1
  exact if_congr Iff.rfl rfl rfl
theorem Certificate.initial_allocation (cert : Certificate ell N t H k) :
    ∃ initial : CountAllocation.Slots (fun u : VisibleNode (levels t H) 0 => k 0 u.val) ↪
      CountAllocation.Population N ell,
      ∀ i, CountAllocation.populationLeader N ell (initial i) = i.1.val := by
  refine CountAllocation.exists_initial_allocation (C := VisibleNode (levels t H) 0)
    (fun u => k 0 u.val) (fun u => u.val) N ell ?_ ?_
  · convert (initial_sum_eq (H := H) (k := k) true).le.trans cert.initial_leaders using 1
    · rfl
    · apply Finset.sum_congr
      · ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        try rfl
      · intro u _
        rfl
  · convert (initial_sum_eq (H := H) (k := k) false).le.trans cert.initial_nonleaders using 1
    · rfl
    · apply Finset.sum_congr
      · ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        try rfl
      · intro u _
        rfl
noncomputable def Certificate.initialEmbedding (cert : Certificate ell N t H k) :
    CountAllocation.Slots (fun u : VisibleNode (levels t H) 0 => k 0 u.val) ↪
      CountAllocation.Population N ell := Classical.choose cert.initial_allocation
theorem Certificate.initialEmbedding_label (cert : Certificate ell N t H k)
    (i : CountAllocation.Slots (fun u : VisibleNode (levels t H) 0 => k 0 u.val)) :
    CountAllocation.populationLeader N ell (cert.initialEmbedding i) = i.1.val :=
  Classical.choose_spec cert.initial_allocation i
noncomputable def Certificate.allocation (cert : Certificate ell N t H k) (r : ℕ) :
    CountAllocation.Slots (fun u : VisibleNode (levels t H) r => k r u.val) ↪
      CountAllocation.Population N ell :=
  CountAllocation.allocation cert.nodeParent (fun r u => k r u.val)
    cert.allocation_bound cert.initialEmbedding r
noncomputable def Certificate.selected (cert : Certificate ell N t H k) (r : ℕ) :
    Finset (CountAllocation.Population N ell) :=
  CountAllocation.selected cert.nodeParent (fun r u => k r u.val)
    cert.allocation_bound cert.initialEmbedding r
noncomputable def Certificate.group (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) : Finset (CountAllocation.Population N ell) :=
  CountAllocation.group cert.nodeParent (fun r u => k r u.val)
    cert.allocation_bound cert.initialEmbedding r u
theorem Certificate.selected_nested (cert : Certificate ell N t H k) (r : ℕ) :
    cert.selected (r + 1) ⊆ cert.selected r :=
  CountAllocation.selected_nested _ _ _ _ r
theorem Certificate.group_card (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) : (cert.group r u).card = k r u.val :=
  CountAllocation.group_card _ _ _ _ r u
theorem Certificate.selected_card (cert : Certificate ell N t H k) (r : ℕ) :
    (cert.selected r).card = ∑ u ∈ levels t H r, k r u := by
  rw [Certificate.selected, CountAllocation.selected_card]
  exact Finset.sum_coe_sort _ _
theorem Certificate.group_subset_parent (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) (r + 1)) :
    cert.group (r + 1) u ⊆ cert.group r (cert.nodeParent r u) :=
  CountAllocation.group_subset_parent _ _ _ _ r u
theorem Certificate.groups_disjoint (cert : Certificate ell N t H k) (r : ℕ)
    {u v : VisibleNode (levels t H) r} (different : u ≠ v) :
    Disjoint (cert.group r u) (cert.group r v) :=
  CountAllocation.groups_disjoint _ _ _ _ r different
theorem Certificate.group_subset_selected (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) : cert.group r u ⊆ cert.selected r :=
  CountAllocation.group_subset_selected _ _ _ _ r u
theorem Certificate.selected_eq_union_groups (cert : Certificate ell N t H k) (r : ℕ) :
    cert.selected r = Finset.univ.biUnion (cert.group r) := by
  classical
  exact CountAllocation.selected_eq_union_groups _ _ _ _ r
theorem Certificate.selected_total_le (cert : Certificate ell N t H k) (r : ℕ) :
    (∑ u ∈ levels t H r, k r u) ≤ N := by
  rw [← cert.selected_card r]
  exact (Finset.card_le_univ _).trans_eq (CountAllocation.population_card N ell cert.order_ge_leaders)
theorem Certificate.count_le_order (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) : k r u.val ≤ N := by
  rw [← cert.group_card r u]
  exact (Finset.card_le_univ _).trans_eq (CountAllocation.population_card N ell cert.order_ge_leaders)
theorem Certificate.group_nonempty (cert : Certificate ell N t H k) (r : ℕ)
    (within : r ≤ t) (u : VisibleNode (levels t H) r) : (cert.group r u).Nonempty := by
  rw [← Finset.card_pos, cert.group_card]
  exact cert.positive r within u.val u.property
theorem input_parent (r : ℕ) (v : FullHistory (r + 1)) :
    input r (parent r v) = input (r + 1) v := by
  have cast_fst (a b : ℕ) (eq : a = b) (w : FullHistory (a + 1)) :
      (cast (congrArg FullHistory (congrArg (· + 1) eq)) w).1 =
        cast (congrArg FullHistory eq) w.1 := by
    cases eq
    rfl
  simp only [input, ancestor, Nat.zero_le, dif_pos, Nat.sub_zero, blackAncestor, parent]
  exact congrArg (blackAncestor 0 r) (cast_fst r (0 + r) (Nat.zero_add r).symm v).symm
theorem input_zero (v : FullHistory 0) : input 0 v = v := rfl
theorem Certificate.allocation_label (cert : Certificate ell N t H k) (r : ℕ)
    (i : CountAllocation.Slots (fun u : VisibleNode (levels t H) r => k r u.val)) :
    CountAllocation.populationLeader N ell (cert.allocation r i) = input r i.1.val := by
  apply CountAllocation.allocation_label cert.nodeParent (fun r u => k r u.val)
    cert.allocation_bound cert.initialEmbedding (fun r u => input r u.val)
    (CountAllocation.populationLeader N ell)
  · intro r u
    exact input_parent r u.val
  · intro i
    exact cert.initialEmbedding_label i
theorem Certificate.group_label (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) (a : CountAllocation.Population N ell)
    (ha : a ∈ cert.group r u) : CountAllocation.populationLeader N ell a = input r u.val := by
  classical
  simp only [Certificate.group, CountAllocation.group, Finset.mem_image, Finset.mem_univ, true_and] at ha
  obtain ⟨j, hj⟩ := ha
  exact (congrArg (CountAllocation.populationLeader N ell) hj.symm).trans (cert.allocation_label r ⟨u, j⟩)
end Counting.Realizability
end
section
namespace Counting.RealizabilityConstruction
open Counting.BalancedVertex
variable {V C : Type*} [Fintype V]
theorem eliminate_eq_of_no_incoming (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (x y : V)
    (zero : D (some x) none = 0) :
    eliminate D matching x y = D (some x) (some y) := by
  classical
  have empty : (Finset.univ.filter (fun i : Incoming D => i.1 = x ∧ (matching i).1 = y)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hx := (Finset.mem_filter.mp hi).2.1
    have positive := Nat.zero_lt_of_lt i.2.isLt
    rw [hx, zero] at positive
    omega
  simp only [eliminate, empty, Finset.card_empty, Nat.add_zero]
theorem eliminate_eq_of_no_outgoing (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (x y : V)
    (zero : D none (some y) = 0) :
    eliminate D matching x y = D (some x) (some y) := by
  classical
  have empty : (Finset.univ.filter (fun i : Incoming D => i.1 = x ∧ (matching i).1 = y)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hy := (Finset.mem_filter.mp hi).2.2
    have positive := Nat.zero_lt_of_lt (matching i).2.isLt
    rw [hy, zero] at positive
    omega
  simp only [eliminate, empty, Finset.card_empty, Nat.add_zero]
theorem eliminate_preserves_isolated_vertex (D : Option V → Option V → Nat)
    (matching : Incoming D ≃ Outgoing D) (z : V)
    (noIn : D (some z) none = 0) (noOut : D none (some z) = 0) :
    (∀ y, eliminate D matching z y = D (some z) (some y)) ∧
    (∀ x, eliminate D matching x z = D (some x) (some z)) :=
  ⟨fun y => eliminate_eq_of_no_incoming D matching z y noIn,
   fun x => eliminate_eq_of_no_outgoing D matching x z noOut⟩
theorem eliminate_colored_incoming [DecidableEq C]
    (D : Option V → Option V → Nat) (matching : Incoming D ≃ Outgoing D)
    (color : V → C) (hubColor : C)
    (tails : ∀ x, 0 < D (some x) none → color x = hubColor)
    (y : V) (c : C) :
    (∑ x : V, if color x = c then eliminate D matching x y else 0) =
      (∑ x : V, if color x = c then D (some x) (some y) else 0) +
      if hubColor = c then D none (some y) else 0 := by
  classical
  let extra (x : V) :=
    (Finset.univ.filter (fun i : Incoming D => i.1 = x ∧ (matching i).1 = y)).card
  have typed (x : V) : (if color x = c then extra x else 0) =
      if hubColor = c then extra x else 0 := by
    by_cases hzero : extra x = 0
    · simp [hzero]
    · have positive : 0 < extra x := Nat.pos_of_ne_zero hzero
      obtain ⟨i, hi⟩ := Finset.card_pos.mp positive
      have hx := (Finset.mem_filter.mp hi).2.1
      have hd : 0 < D (some x) none := by
        have h := Nat.zero_lt_of_lt i.2.isLt
        simpa only [hx] using h
      rw [tails x hd]
  calc
    _ = (∑ x : V, if color x = c then D (some x) (some y) else 0) +
        ∑ x : V, if color x = c then extra x else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : color x = c <;> simp [hx, eliminate, extra]
    _ = (∑ x : V, if color x = c then D (some x) (some y) else 0) +
        if hubColor = c then D none (some y) else 0 := by
      congr 1
      simp only [typed]
      rw [Finset.sum_ite_irrel]
      by_cases h : hubColor = c
      · simpa only [h, if_true] using shortcut_column_sum D matching y
      · simp [h]
end Counting.RealizabilityConstruction
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityConstruction
open DirectedCounting
structure RoundData (A U W : Type*) where
  old : A → Option U
  new : A → Option W
  parent : W → U
  degree : W → Nat
  red : U → W → Nat
  nested : ∀ a v, new a = some v → old a = some (parent v)
namespace RoundData
variable {A U W : Type*} [Fintype A] (d : RoundData A U W)
noncomputable def retainedSupply (a : A) (u : U) : Nat := by
  classical
  exact match d.new a with
    | none => 0
    | some v => if d.parent v = u then d.degree v else 0
def requiredReceipt (u : U) (a : A) : Nat :=
  match d.new a with
  | none => 0
  | some v => d.red u v
noncomputable def supply (u : U) : Nat := ∑ a : A, d.retainedSupply a u
noncomputable def demand (u : U) : Nat := ∑ a : A, d.requiredReceipt u a
noncomputable def outside : Finset A := by
  classical
  exact Finset.univ.filter (fun a => d.new a = none)
noncomputable def leaving (u : U) : Finset A := by
  classical
  exact d.outside.filter (fun a => d.old a = some u)
noncomputable def pick (s : Finset A) : Option A :=
  if h : s.Nonempty then some (Classical.choose h) else none
omit [Fintype A] in
theorem pick_eq_some_mem {s : Finset A} {a : A} (h : pick s = some a) : a ∈ s := by
  classical
  unfold pick at h
  split at h
  · cases h
    exact Classical.choose_spec _
  · contradiction
omit [Fintype A] in
theorem pick_none_iff (s : Finset A) : pick s = none ↔ ¬ s.Nonempty := by
  classical
  simp [pick]
omit [Fintype A] in
theorem pick_some_iff (s : Finset A) : (pick s).isSome = true ↔ s.Nonempty := by
  classical
  simp [pick]
noncomputable def center : Option A := pick d.outside
noncomputable def leaver (u : U) : Option A := pick (d.leaving u)
theorem center_is_outside {a : A} (h : d.center = some a) : d.new a = none := by
  exact (Finset.mem_filter.mp (pick_eq_some_mem h)).2
theorem leaver_properties (u : U) {a : A} (h : d.leaver u = some a) :
    d.new a = none ∧ d.old a = some u := by
  classical
  have hm := Finset.mem_filter.mp (pick_eq_some_mem h)
  exact ⟨(Finset.mem_filter.mp hm.1).2, hm.2⟩
theorem leaver_none_of_center_none (h : d.center = none) (u : U) : d.leaver u = none := by
  classical
  apply (pick_none_iff _).mpr
  intro hleaving
  apply (pick_none_iff _).mp h
  obtain ⟨a, ha⟩ := hleaving
  exact ⟨a, (Finset.mem_filter.mp ha).1⟩
noncomputable def extraIn (a : A) (u : U) : Nat := by
  classical
  exact if d.leaver u = some a then d.demand u + 1 else 0
noncomputable def extraOut (u : U) (a : A) : Nat := by
  classical
  exact if d.center = some a then
    if (d.leaver u).isSome then d.supply u + 1 else d.supply u - d.demand u
  else 0
noncomputable def outsideArc (a b : A) : Nat := by
  classical
  exact if d.new a = none ∧ d.new b = none ∧ a ≠ b ∧
    (d.center = some a ∨ d.center = some b) then 1 else 0
noncomputable def expanded : A ⊕ U → A ⊕ U → Nat
  | .inl a, .inl b => d.outsideArc a b
  | .inl a, .inr u => d.retainedSupply a u + d.extraIn a u
  | .inr u, .inl a => d.requiredReceipt u a + d.extraOut u a
  | .inr _, .inr _ => 0
theorem sum_at_pick [DecidableEq A] (o : Option A) (w : Nat) :
    (∑ a : A, if o = some a then w else 0) = if o.isSome then w else 0 := by
  classical
  cases o with
  | none => simp
  | some a => simp
theorem expanded_aux_in [Fintype U] (u : U) :
    (∑ x : A ⊕ U, d.expanded x (.inr u)) =
      d.supply u + if (d.leaver u).isSome then d.demand u + 1 else 0 := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [expanded, Finset.sum_const_zero, Nat.add_zero, Finset.sum_add_distrib]
  rw [show (∑ a : A, d.extraIn a u) = if (d.leaver u).isSome then d.demand u + 1 else 0 from
    sum_at_pick (d.leaver u) (d.demand u + 1)]
  rfl
theorem expanded_aux_out [Fintype U] (u : U) :
    (∑ x : A ⊕ U, d.expanded (.inr u) x) =
      d.demand u + if d.center.isSome then
        if (d.leaver u).isSome then d.supply u + 1 else d.supply u - d.demand u
      else 0 := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [expanded, Finset.sum_const_zero, Nat.add_zero, Finset.sum_add_distrib]
  rw [show (∑ a : A, d.extraOut u a) = if d.center.isSome then
      if (d.leaver u).isSome then d.supply u + 1 else d.supply u - d.demand u else 0 from
    sum_at_pick d.center _]
  rfl
structure Balanced : Prop where
  full : d.center = none → ∀ u, d.supply u = d.demand u
  proper : d.center ≠ none → ∀ u, d.leaver u = none → d.demand u ≤ d.supply u
theorem expanded_balanced [Fintype U] (balance : d.Balanced) (u : U) :
    (∑ x : A ⊕ U, d.expanded x (.inr u)) =
      ∑ x : A ⊕ U, d.expanded (.inr u) x := by
  rw [d.expanded_aux_in, d.expanded_aux_out]
  cases hc : d.center with
  | none => simp [d.leaver_none_of_center_none hc u, balance.full hc u]
  | some a =>
    cases hl : d.leaver u with
    | none =>
      have h := balance.proper (by simp [hc]) u hl
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero]
      omega
    | some b => simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
theorem expanded_aux_loopless (u v : U) : d.expanded (.inr u) (.inr v) = 0 := rfl
theorem expanded_tails_typed (a : A) (u : U) (positive : 0 < d.expanded (.inl a) (.inr u)) :
    d.old a = some u := by
  classical
  change 0 < d.retainedSupply a u + d.extraIn a u at positive
  cases hn : d.new a with
  | none =>
    simp only [retainedSupply, hn, extraIn, Nat.zero_add] at positive
    split at positive
    · exact (d.leaver_properties u ‹_›).2
    · omega
  | some v =>
    have extra : d.extraIn a u = 0 := by
      unfold extraIn
      split
      · have h := (d.leaver_properties u ‹_›).1
        simp [hn] at h
      · rfl
    simp only [retainedSupply, hn, extra, Nat.add_zero] at positive
    split at positive
    · simpa only [‹d.parent v = u›] using d.nested a v hn
    · omega
theorem expanded_selected_receipt (u : U) (a : A) (v : W) (selected : d.new a = some v) :
    d.expanded (.inr u) (.inl a) = d.red u v := by
  classical
  have extra : d.extraOut u a = 0 := by
    unfold extraOut
    split
    · have h := d.center_is_outside ‹_›
      simp [selected] at h
    · rfl
  simp [expanded, requiredReceipt, selected, extra]
theorem expanded_selected_outdegree [Fintype U] (a : A) (v : W) (selected : d.new a = some v) :
    (∑ x : A ⊕ U, d.expanded (.inl a) x) = d.degree v := by
  classical
  have extra (u : U) : d.extraIn a u = 0 := by
    unfold extraIn
    split
    · have h := (d.leaver_properties u ‹_›).1
      simp [selected] at h
    · rfl
  rw [Fintype.sum_sum_type]
  simp [expanded, outsideArc, retainedSupply, selected, extra, eq_comm]
end RoundData
end Counting.RealizabilityConstruction
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
open RealizabilityConstruction
variable {ell N t : ℕ} {H : FullHistory t} {k : Counts}
noncomputable def Certificate.tag (cert : Certificate ell N t H k) (r : ℕ)
    (a : CountAllocation.Population N ell) : Option (VisibleNode (levels t H) r) :=
  if h : ∃ u, a ∈ cert.group r u then some (Classical.choose h) else none
theorem Certificate.tag_some_iff (cert : Certificate ell N t H k) (r : ℕ)
    (a : CountAllocation.Population N ell) (u : VisibleNode (levels t H) r) :
    cert.tag r a = some u ↔ a ∈ cert.group r u := by
  classical
  unfold Certificate.tag
  split
  · rename_i h
    have mem := Classical.choose_spec h
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ mem
    · intro hu
      congr 1
      by_contra different
      exact Finset.disjoint_left.mp (cert.groups_disjoint r different) mem hu
  · rename_i h
    constructor
    · intro heq
      cases heq
    · intro hu
      exact (h ⟨u, hu⟩).elim
theorem Certificate.tag_none_iff (cert : Certificate ell N t H k) (r : ℕ)
    (a : CountAllocation.Population N ell) : cert.tag r a = none ↔ a ∉ cert.selected r := by
  classical
  rw [cert.selected_eq_union_groups]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  unfold Certificate.tag
  split <;> simp_all
theorem Certificate.tag_nested (cert : Certificate ell N t H k) (r : ℕ)
    (a : CountAllocation.Population N ell) (v : VisibleNode (levels t H) (r + 1))
    (selected : cert.tag (r + 1) a = some v) : cert.tag r a = some (cert.nodeParent r v) :=
  (cert.tag_some_iff r a _).mpr (cert.group_subset_parent r v ((cert.tag_some_iff (r + 1) a v).mp selected))
theorem Certificate.tag_sum (cert : Certificate ell N t H k) (r : ℕ)
    (f : VisibleNode (levels t H) r → ℕ) :
    (∑ u : VisibleNode (levels t H) r, k r u.val * f u) =
      ∑ a : CountAllocation.Population N ell, (cert.tag r a).elim 0 f := by
  classical
  calc
    _ = ∑ u : VisibleNode (levels t H) r, ∑ a ∈ cert.group r u, (cert.tag r a).elim 0 f := by
      apply Finset.sum_congr rfl
      intro u _
      rw [show (∑ a ∈ cert.group r u, (cert.tag r a).elim 0 f) = ∑ _a ∈ cert.group r u, f u from
        Finset.sum_congr rfl (fun a ha => by rw [(cert.tag_some_iff r a u).mpr ha]; rfl)]
      simp [cert.group_card]
    _ = ∑ a ∈ cert.selected r, (cert.tag r a).elim 0 f := by
      rw [cert.selected_eq_union_groups, Finset.sum_biUnion]
      intro u _ v _ hne
      exact cert.groups_disjoint r hne
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ outside
      rw [(cert.tag_none_iff r a).mpr outside]
      rfl
noncomputable def Certificate.roundData (cert : Certificate ell N t H k) (r : ℕ) :
    RoundData (CountAllocation.Population N ell)
      (VisibleNode (levels t H) r) (VisibleNode (levels t H) (r + 1)) where
  old := cert.tag r
  new := cert.tag (r + 1)
  parent := cert.nodeParent r
  degree := fun v => degree r v.val
  red := fun u v => red r u.val v.val
  nested := cert.tag_nested r
theorem Certificate.round_supply (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) :
    (cert.roundData r).supply u = supply (levels t H) k r u.val := by
  classical
  have sum := cert.tag_sum (r + 1) (fun v => if cert.nodeParent r v = u then degree r v.val else 0)
  have equal : (cert.roundData r).supply u = ∑ a : CountAllocation.Population N ell,
      (cert.tag (r + 1) a).elim 0 (fun v => if cert.nodeParent r v = u then degree r v.val else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    cases hn : cert.tag (r + 1) a <;> simp [RoundData.retainedSupply, Certificate.roundData, hn]
  rw [equal, ← sum]
  simp only [supply, children, Finset.sum_filter, mul_ite, Nat.mul_zero, Subtype.ext_iff, Certificate.nodeParent_val]
  exact Finset.sum_coe_sort (levels t H (r + 1))
    (fun v => if parent r v = u.val then k (r + 1) v * degree r v else 0)
theorem Certificate.round_demand (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) :
    (cert.roundData r).demand u = demand (levels t H) k r u.val := by
  classical
  have equal : (cert.roundData r).demand u = ∑ a : CountAllocation.Population N ell,
      (cert.tag (r + 1) a).elim 0 (fun v => red r u.val v.val) := by
    apply Finset.sum_congr rfl
    intro a _
    cases hn : cert.tag (r + 1) a <;> simp [RoundData.requiredReceipt, Certificate.roundData, hn]
  rw [equal, ← cert.tag_sum]
  exact Finset.sum_coe_sort (levels t H (r + 1)) (fun v => k (r + 1) v * red r u.val v)
theorem Certificate.round_outside (cert : Certificate ell N t H k) (r : ℕ) :
    (cert.roundData r).outside = Finset.univ \ cert.selected (r + 1) := by
  classical
  ext a
  simp only [RoundData.outside, Certificate.roundData, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_sdiff]
  exact cert.tag_none_iff (r + 1) a
theorem Certificate.round_hidden (cert : Certificate ell N t H k) (r : ℕ) :
    (cert.roundData r).outside.card = hidden N (levels t H) k r := by
  classical
  rw [cert.round_outside, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, CountAllocation.population_card N ell cert.order_ge_leaders, cert.selected_card]
  rfl
theorem Certificate.round_leaving (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) :
    (cert.roundData r).leaving u = cert.group r u \ cert.selected (r + 1) := by
  classical
  ext a
  simp only [RoundData.leaving, RoundData.outside, Certificate.roundData, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff]
  rw [cert.tag_none_iff, cert.tag_some_iff]
  exact and_comm
theorem Certificate.retained_card (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) :
    (cert.selected (r + 1) ∩ cert.group r u).card = childCount (levels t H) k r u.val := by
  classical
  have tags := cert.tag_sum (r + 1) (fun v => if cert.nodeParent r v = u then 1 else 0)
  have left : (∑ v : VisibleNode (levels t H) (r + 1),
      k (r + 1) v.val * (if cert.nodeParent r v = u then 1 else 0)) = childCount (levels t H) k r u.val := by
    simp only [childCount, children, Finset.sum_filter, mul_ite, Nat.mul_one, Nat.mul_zero,
      Subtype.ext_iff, Certificate.nodeParent_val]
    exact Finset.sum_coe_sort (levels t H (r + 1)) (fun v => if parent r v = u.val then k (r + 1) v else 0)
  have right : (∑ a : CountAllocation.Population N ell,
      (cert.tag (r + 1) a).elim 0 (fun v => if cert.nodeParent r v = u then 1 else 0)) =
      (cert.selected (r + 1) ∩ cert.group r u).card := by
    calc
      _ = ∑ a : CountAllocation.Population N ell,
          if a ∈ cert.selected (r + 1) ∩ cert.group r u then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        cases hn : cert.tag (r + 1) a with
        | none =>
          have outside := (cert.tag_none_iff (r + 1) a).mp hn
          simp [outside]
        | some v =>
          have member := (cert.tag_some_iff (r + 1) a v).mp hn
          have selected := cert.group_subset_selected (r + 1) v member
          have old := cert.tag_nested r a v hn
          have eq : a ∈ cert.group r u ↔ cert.nodeParent r v = u := by
            rw [← cert.tag_some_iff, old, Option.some.injEq]
          simp only [Option.elim_some, Finset.mem_inter, selected, true_and, eq]
      _ = _ := by simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  exact right.symm.trans (tags.symm.trans left)
theorem Certificate.round_leaving_card (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) :
    ((cert.roundData r).leaving u).card = leaving (levels t H) k r u.val := by
  classical
  rw [cert.round_leaving, Finset.card_sdiff, cert.group_card, cert.retained_card]
  rfl
theorem Certificate.round_center_none_iff (cert : Certificate ell N t H k) (r : ℕ) :
    (cert.roundData r).center = none ↔ hidden N (levels t H) k r = 0 := by
  rw [RoundData.center, RoundData.pick_none_iff, ← Finset.card_pos, cert.round_hidden]
  omega
theorem Certificate.round_leaver_none_iff (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) :
    (cert.roundData r).leaver u = none ↔ leaving (levels t H) k r u.val = 0 := by
  rw [RoundData.leaver, RoundData.pick_none_iff, ← Finset.card_pos, cert.round_leaving_card]
  omega
theorem Certificate.round_balanced (cert : Certificate ell N t H k) (r : ℕ) (before : r < t) :
    (cert.roundData r).Balanced where
  full := by
    intro center u
    rw [cert.round_supply, cert.round_demand]
    exact cert.balance_full r before ((cert.round_center_none_iff r).mp center) u.val u.property
  proper := by
    intro center u leaver
    rw [cert.round_supply, cert.round_demand]
    exact cert.balance_no_leaving r before
      (Nat.pos_of_ne_zero (fun hz => center ((cert.round_center_none_iff r).mpr hz)))
      u.val u.property ((cert.round_leaver_none_iff r u).mp leaver)
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityConstruction
open DirectedCounting Relation
theorem connected_of_representatives {A Q : Type*} [Nontrivial Q]
    (physical : A → A → Prop) (types : Q → Q → Prop) (rep : A → Q → Prop)
    (covered : ∀ a, ∃ q, rep a q) (inhabited : ∀ q, ∃ a, rep a q)
    (liftEdge : ∀ p q, types p q → ∀ a b, rep a p → rep b q → ReflTransGen physical a b)
    (connected : StronglyConnected types) : StronglyConnected physical := by
  have liftPath : ∀ p q, TransGen types p q →
      ∀ a b, rep a p → rep b q → ReflTransGen physical a b := by
    intro p q path
    induction path with
    | single edge => exact liftEdge _ _ edge
    | @tail q r path edge ih =>
      intro a b ha hb
      obtain ⟨c, hc⟩ := inhabited q
      exact (ih a c ha hc).trans (liftEdge q r edge c b hc hb)
  have strict (p q : Q) (different : p ≠ q) : TransGen types p q := by
    obtain eq | path := reflTransGen_iff_eq_or_transGen.mp (connected p q)
    · exact False.elim (different eq.symm)
    · exact path
  intro a b
  obtain ⟨p, ha⟩ := covered a
  obtain ⟨q, hb⟩ := covered b
  by_cases eq : p = q
  · obtain ⟨r, hr⟩ := exists_ne p
    obtain ⟨c, hc⟩ := inhabited r
    exact (liftPath p r (strict p r hr.symm) a c ha hc).trans
      (liftPath r q (strict r q (by simpa [← eq] using hr)) c b hc hb)
  · exact liftPath p q (strict p q eq) a b ha hb
namespace RoundData
variable {A U W : Type*} [Fintype A] (d : RoundData A U W)
abbrev OutsideVertex := {_z : Unit // d.center.isSome = true}
abbrev TypeVertex := W ⊕ (U ⊕ d.OutsideVertex)
def typeArc : d.TypeVertex → d.TypeVertex → Prop
  | .inl v, .inr (.inl u) => d.parent v = u ∧ 0 < d.degree v
  | .inr (.inl u), .inl v => 0 < d.red u v
  | .inr (.inr _), .inr (.inl u) => (d.leaver u).isSome = true
  | .inr (.inl u), .inr (.inr _) =>
      (d.leaver u).isSome = true ∨ d.demand u < d.supply u
  | _, _ => False
def represents : A ⊕ U → d.TypeVertex → Prop
  | .inl a, .inl v => d.new a = some v
  | .inl a, .inr (.inr _) => d.new a = none
  | .inr u, .inr (.inl v) => u = v
  | _, _ => False
theorem center_exists_of_outside (a : A) (outside : d.new a = none) :
    d.center.isSome = true := by
  classical
  apply (pick_some_iff _).mpr
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, outside⟩⟩
theorem physical_represented (x : A ⊕ U) : ∃ q, d.represents x q := by
  cases x with
  | inr u => exact ⟨.inr (.inl u), rfl⟩
  | inl a =>
    cases hn : d.new a with
    | some v => exact ⟨.inl v, hn⟩
    | none => exact ⟨.inr (.inr ⟨(), d.center_exists_of_outside a hn⟩), hn⟩
theorem type_represented (newNonempty : ∀ v, ∃ a, d.new a = some v) (q : d.TypeVertex) :
    ∃ x, d.represents x q := by
  rcases q with v | u | j
  · obtain ⟨a, ha⟩ := newNonempty v
    exact ⟨.inl a, ha⟩
  · exact ⟨.inr u, rfl⟩
  · have hj := j.property
    cases hc : d.center with
    | none => simp [hc] at hj
    | some a => exact ⟨.inl a, d.center_is_outside hc⟩
theorem outside_reachable (a b : A) (ha : d.new a = none) (hb : d.new b = none) :
    ReflTransGen (fun x y => 0 < d.expanded x y) (.inl a) (.inl b) := by
  classical
  have existsCenter := d.center_exists_of_outside a ha
  cases hc : d.center with
  | none => simp [hc] at existsCenter
  | some c =>
    have hout := d.center_is_outside hc
    have first : ReflTransGen (fun x y => 0 < d.expanded x y) (.inl a) (.inl c) := by
      by_cases eq : a = c
      · subst a; exact .refl
      · exact .single (by simp [expanded, outsideArc, ha, hout, eq, hc])
    have last : ReflTransGen (fun x y => 0 < d.expanded x y) (.inl c) (.inl b) := by
      by_cases eq : c = b
      · subst b; exact .refl
      · exact .single (by simp [expanded, outsideArc, hb, hout, eq, hc])
    exact first.trans last
theorem type_edge_lifts (p q : d.TypeVertex) (edge : d.typeArc p q)
    (x y : A ⊕ U) (hx : d.represents x p) (hy : d.represents y q) :
    ReflTransGen (fun a b => 0 < d.expanded a b) x y := by
  classical
  rcases p with v | u | j <;> rcases q with w | z | i
  all_goals simp only [typeArc] at edge
  · rcases x with a | a <;> rcases y with b | b
    all_goals simp only [represents] at hx hy
    subst b
    exact .single (by
      have h : d.retainedSupply a z = d.degree v := by simp [retainedSupply, hx, edge.1]
      change 0 < d.retainedSupply a z + d.extraIn a z
      rw [h]
      omega)
  · rcases x with a | a <;> rcases y with b | b
    all_goals simp only [represents] at hx hy
    subst a
    exact .single (by rw [d.expanded_selected_receipt u b w hy]; exact edge)
  · rcases x with a | a <;> rcases y with b | b
    all_goals simp only [represents] at hx hy
    subst a
    have hj := i.property
    cases hc : d.center with
    | none => simp [hc] at hj
    | some c =>
      have first : 0 < d.expanded (.inr u) (.inl c) := by
        change 0 < d.requiredReceipt u c + d.extraOut u c
        simp only [extraOut, hc, if_true]
        rcases edge with hl | more
        · simp only [hl, if_true]; omega
        · cases hl : d.leaver u with
          | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
          | some e => simp only [Option.isSome_some, ↓reduceIte]; omega
      exact ReflTransGen.head first (d.outside_reachable c b (d.center_is_outside hc) hy)
  · rcases x with a | a <;> rcases y with b | b
    all_goals simp only [represents] at hx hy
    subst b
    cases hl : d.leaver z with
    | none => simp [hl] at edge
    | some c =>
      have hc := (d.leaver_properties z hl).1
      have last : 0 < d.expanded (.inl c) (.inr z) := by
        simp [expanded, extraIn, hl]
      exact (d.outside_reachable a c hx hc).tail last
theorem expanded_connected [Nonempty W] [Nonempty U]
    (newNonempty : ∀ v, ∃ a, d.new a = some v)
    (connected : StronglyConnected d.typeArc) :
    StronglyConnected (fun x y => 0 < d.expanded x y) := by
  letI : Nontrivial d.TypeVertex := ⟨⟨.inl (Classical.choice inferInstance),
    .inr (.inl (Classical.choice inferInstance)), Sum.inl_ne_inr⟩⟩
  exact connected_of_representatives _ _ d.represents d.physical_represented
    (d.type_represented newNonempty) d.type_edge_lifts connected
end RoundData
end Counting.RealizabilityConstruction
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal RealizabilityConstruction
variable {ell N t : ℕ} {H : FullHistory t} {k : Counts}
theorem occurrences_nonempty (r d : ℕ) (H : FullHistory (r + d)) :
    (occurrences r d H).Nonempty := by
  induction d with
  | zero => exact Finset.singleton_nonempty H
  | succ d ih => exact (ih H.1).mono Finset.subset_union_left
theorem levels_nonempty (r : ℕ) (within : r ≤ t) : (levels t H r).Nonempty := by
  unfold levels
  rw [dif_pos within]
  exact occurrences_nonempty _ _ _
theorem Certificate.round_center_some_iff (cert : Certificate ell N t H k) (r : ℕ) :
    (cert.roundData r).center.isSome = true ↔ 0 < hidden N (levels t H) k r := by
  have iff := cert.round_center_none_iff r
  cases hc : (cert.roundData r).center with
  | none => simp only [hc, true_iff] at iff; simp [iff]
  | some a => simp only [hc, Option.some_ne_none, false_iff] at iff; simpa [hc] using Nat.pos_of_ne_zero iff
theorem Certificate.round_leaver_some_iff (cert : Certificate ell N t H k) (r : ℕ)
    (u : VisibleNode (levels t H) r) :
    ((cert.roundData r).leaver u).isSome = true ↔ 0 < leaving (levels t H) k r u.val := by
  have iff := cert.round_leaver_none_iff r u
  cases hc : (cert.roundData r).leaver u with
  | none => simp only [hc, true_iff] at iff; simp [iff]
  | some a => simp only [hc, Option.some_ne_none, false_iff] at iff; simpa [hc] using Nat.pos_of_ne_zero iff
noncomputable def Certificate.outsideEquiv (cert : Certificate ell N t H k) (r : ℕ) :
    Fin (outsideSize N (levels t H) k r) ≃ (cert.roundData r).OutsideVertex where
  toFun j := ⟨(), (cert.round_center_some_iff r).mpr (by
    have hj := j.isLt
    by_contra hn
    simp [outsideSize, hn] at hj)⟩
  invFun x := ⟨0, by
    have hp := (cert.round_center_some_iff r).mp x.property
    simp [outsideSize, hp]⟩
  left_inv j := by
    apply Fin.ext
    change 0 = j.val
    have hj := j.isLt
    unfold outsideSize at hj
    split at hj <;> omega
  right_inv x := by
    apply Subtype.ext
    exact Unit.ext _ _
noncomputable def Certificate.typeEquiv (cert : Certificate ell N t H k) (r : ℕ) :
    RoundVertex N (levels t H) k r ≃ (cert.roundData r).TypeVertex :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (cert.outsideEquiv r))
theorem Certificate.typeArc_iff (cert : Certificate ell N t H k) (r : ℕ)
    (x y : RoundVertex N (levels t H) k r) :
    (cert.roundData r).typeArc (cert.typeEquiv r x) (cert.typeEquiv r y) ↔
      roundArc N (levels t H) k r x y := by
  rcases x with v | u | j <;> rcases y with w | z | i
  all_goals simp only [Certificate.typeEquiv, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
    RoundData.typeArc, roundArc]
  · change (cert.nodeParent r v = z ∧ 0 < degree r v.val) ↔ _
    simp only [Subtype.ext_iff, Certificate.nodeParent_val]
  · rfl
  · rw [cert.round_leaver_some_iff, cert.round_demand, cert.round_supply]
  · exact cert.round_leaver_some_iff r z
theorem Certificate.type_connected (cert : Certificate ell N t H k) (r : ℕ)
    (before : r < t) (many : 1 < N) : StronglyConnected (cert.roundData r).typeArc := by
  have liftPath : ∀ x y, Relation.ReflTransGen (roundArc N (levels t H) k r) x y →
      Relation.ReflTransGen (cert.roundData r).typeArc (cert.typeEquiv r x) (cert.typeEquiv r y) := by
    intro x y path
    induction path with
    | refl => exact .refl
    | @tail y z p edge ih => exact ih.tail ((cert.typeArc_iff r y z).mpr edge)
  intro x y
  simpa using liftPath (cert.typeEquiv r |>.symm x) (cert.typeEquiv r |>.symm y)
    (cert.connected r before many _ _)
theorem Certificate.new_type_represented (cert : Certificate ell N t H k) (r : ℕ)
    (before : r < t) (v : VisibleNode (levels t H) (r + 1)) :
    ∃ a, (cert.roundData r).new a = some v := by
  obtain ⟨a, ha⟩ := cert.group_nonempty (r + 1) (by omega) v
  exact ⟨a, (cert.tag_some_iff (r + 1) a v).mpr ha⟩
theorem Certificate.expanded_connected (cert : Certificate ell N t H k) (r : ℕ)
    (before : r < t) (many : 1 < N) :
    StronglyConnected (fun x y => 0 < (cert.roundData r).expanded x y) := by
  letI : Nonempty (VisibleNode (levels t H) r) :=
    ⟨⟨(levels_nonempty (H := H) r (by omega)).choose, (levels_nonempty (H := H) r (by omega)).choose_spec⟩⟩
  letI : Nonempty (VisibleNode (levels t H) (r + 1)) :=
    ⟨⟨(levels_nonempty (H := H) (r + 1) (by omega)).choose,
      (levels_nonempty (H := H) (r + 1) (by omega)).choose_spec⟩⟩
  exact (cert.roundData r).expanded_connected (cert.new_type_represented r before) (cert.type_connected r before many)
end Counting.Realizability
end
section
namespace Counting.RealizabilityConstruction
open DirectedCounting BalancedVertex
open scoped BigOperators
universe u v w
variable {A : Type u} {U : Type v} {C : Type w}
noncomputable def separateHub (z : U) : Option (A ⊕ {u : U // u ≠ z}) ≃ A ⊕ U := by
  classical
  exact {
    toFun := fun q => match q with
      | none => .inr z
      | some (.inl a) => .inl a
      | some (.inr u) => .inr u.val
    invFun := fun q => match q with
      | .inl a => some (.inl a)
      | .inr u => if h : u = z then none else some (.inr ⟨u, h⟩)
    left_inv := by
      intro q
      cases q with
      | none => simp
      | some q =>
        cases q with
        | inl a => rfl
        | inr u => simp [u.property]
    right_inv := by
      intro q
      cases q with
      | inl a => rfl
      | inr u => by_cases h : u = z <;> simp [h]
  }
@[simp] theorem separateHub_none (z : U) : separateHub (A := A) z none = .inr z := rfl
@[simp] theorem separateHub_physical (z : U) (a : A) : separateHub z (some (.inl a)) = .inl a := rfl
@[simp] theorem separateHub_auxiliary (z : U) (a : {u : U // u ≠ z}) :
    separateHub (A := A) z (some (.inr a)) = .inr a.val := rfl
theorem stronglyConnected_reindex {S T : Type*} (e : S ≃ T) (D : T → T → Nat)
    (connected : StronglyConnected (fun x y => 0 < D x y)) :
    StronglyConnected (fun x y => 0 < D (e x) (e y)) := by
  have mapped : ∀ a b, Relation.ReflTransGen (fun x y => 0 < D x y) a b →
      Relation.ReflTransGen (fun x y => 0 < D (e x) (e y)) (e.symm a) (e.symm b) := by
    intro a b path
    induction path with
    | refl => exact .refl
    | @tail a b _ edge ih => exact ih.tail (by simpa using edge)
  intro a b
  simpa using mapped (e a) (e b) (connected (e a) (e b))
structure ManyEliminated [Fintype A] [Fintype U] [DecidableEq C]
    (D : (A ⊕ U) → (A ⊕ U) → Nat) (color : A → C) (hub : U → C)
    (E : A → A → Nat) : Prop where
  connected : StronglyConnected (fun x y => 0 < E x y)
  outdegree : ∀ x, (∑ y : A, E x y) = ∑ y : A ⊕ U, D (.inl x) y
  colored : ∀ y c,
    (∑ x : A, if color x = c then E x y else 0) =
      (∑ x : A, if color x = c then D (.inl x) (.inl y) else 0) +
      ∑ u : U, if hub u = c then D (.inr u) (.inl y) else 0
  untouched : ∀ x, (∀ u, D (.inl x) (.inr u) = 0) → ∀ y, E x y = D (.inl x) (.inl y)
theorem eliminate_many_colored [Fintype A] [Nonempty A] [Fintype U] [DecidableEq C]
    (D : (A ⊕ U) → (A ⊕ U) → Nat) (color : A → C) (hub : U → C)
    (independent : ∀ u v, D (.inr u) (.inr v) = 0)
    (balanced : ∀ u, (∑ x : A, D (.inl x) (.inr u)) = ∑ x : A, D (.inr u) (.inl x))
    (connected : StronglyConnected (fun x y => 0 < D x y))
    (tails : ∀ x u, 0 < D (.inl x) (.inr u) → color x = hub u) :
    ∃ E : A → A → Nat, ManyEliminated D color hub E := by
  classical
  have aux : ∀ n (U : Type v) [Fintype U], Fintype.card U = n →
      ∀ (D : (A ⊕ U) → (A ⊕ U) → Nat) (hub : U → C),
        (∀ u v, D (.inr u) (.inr v) = 0) →
        (∀ u, (∑ x : A, D (.inl x) (.inr u)) = ∑ x : A, D (.inr u) (.inl x)) →
        StronglyConnected (fun x y => 0 < D x y) →
        (∀ x u, 0 < D (.inl x) (.inr u) → color x = hub u) →
        ∃ E : A → A → Nat, ManyEliminated D color hub E := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U finite order D hub independent balanced connected tails
      rcases isEmpty_or_nonempty U with empty | nonempty
      · letI : IsEmpty U := empty
        let E : A → A → Nat := fun x y => D (.inl x) (.inl y)
        have extract : ∀ x y : A ⊕ U, Relation.ReflTransGen (fun x y => 0 < D x y) x y →
            ∀ a b, x = .inl a → y = .inl b → Relation.ReflTransGen (fun a b => 0 < E a b) a b := by
          intro x y path
          induction path with
          | refl => intro a b ha hb; cases ha; cases hb; exact .refl
          | @tail x y _ edge hp =>
              intro a b ha hb
              cases x with
              | inl c => exact (hp a c ha rfl).tail (by cases hb; exact edge)
              | inr u => exact isEmptyElim u
        refine ⟨E, ?_⟩
        constructor
        · intro a b
          exact extract _ _ (connected (.inl a) (.inl b)) a b rfl rfl
        · intro x
          simp [Fintype.sum_sum_type, E]
        · intro y c
          simp [E]
        · intro x _ y
          rfl
      · letI : Nonempty U := nonempty
        let z : U := Classical.choice nonempty
        let R := {u : U // u ≠ z}
        let e : Option (A ⊕ R) ≃ A ⊕ U := separateHub z
        let D' : Option (A ⊕ R) → Option (A ⊕ R) → Nat := fun x y => D (e x) (e y)
        have loopless : D' none none = 0 := independent z z
        have balance : (∑ x : A ⊕ R, D' (some x) none) = ∑ x : A ⊕ R, D' none (some x) := by
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          change (∑ x : A, D (.inl x) (.inr z)) + (∑ u : R, D (.inr u.val) (.inr z)) =
            (∑ x : A, D (.inr z) (.inl x)) + (∑ u : R, D (.inr z) (.inr u.val))
          simp only [independent, Finset.sum_const_zero, Nat.add_zero]
          exact balanced z
        have connected' : StronglyConnected (fun x y => 0 < D' x y) :=
          stronglyConnected_reindex e D connected
        obtain ⟨matching, connected₁⟩ := eliminate_balanced_vertex D' loopless balance connected'
        let D₁ : (A ⊕ R) → (A ⊕ R) → Nat := eliminate D' matching
        have row (u : R) (q : A ⊕ R) : D₁ (.inr u) q = D (.inr u.val) (e (some q)) :=
          eliminate_eq_of_no_incoming D' matching (.inr u) q (independent u.val z)
        have column (u : R) (q : A ⊕ R) : D₁ q (.inr u) = D (e (some q)) (.inr u.val) :=
          eliminate_eq_of_no_outgoing D' matching q (.inr u) (independent z u.val)
        have independent₁ : ∀ u v : R, D₁ (.inr u) (.inr v) = 0 := by
          intro u v
          exact (row u (.inr v)).trans (independent u.val v.val)
        have balanced₁ : ∀ u : R, (∑ x : A, D₁ (.inl x) (.inr u)) =
            ∑ x : A, D₁ (.inr u) (.inl x) := by
          intro u
          simp only [column, row]
          exact balanced u.val
        have tails₁ : ∀ x (u : R), 0 < D₁ (.inl x) (.inr u) → color x = hub u.val := by
          intro x u positive
          rw [column] at positive
          exact tails x u.val positive
        have smaller : Fintype.card R < n := by
          rw [← order]
          exact Fintype.card_subtype_lt (x := z) (by simp)
        obtain ⟨E, result⟩ := ih (Fintype.card R) smaller R rfl D₁ (fun u => hub u.val)
          independent₁ balanced₁ connected₁ tails₁
        refine ⟨E, ?_⟩
        constructor
        · exact result.connected
        · intro x
          calc
            (∑ y : A, E x y) = ∑ y : A ⊕ R, D₁ (.inl x) y := result.outdegree x
            _ = ∑ y : Option (A ⊕ R), D' (some (.inl x)) y := eliminate_outdegree D' matching (.inl x)
            _ = ∑ y : A ⊕ U, D (.inl x) y := e.sum_comp (fun y => D (.inl x) y)
        · intro y c
          let color₁ : A ⊕ R → C := Sum.elim color (fun u => hub u.val)
          have typed : ∀ q : A ⊕ R, 0 < D' (some q) none → color₁ q = hub z := by
            intro q positive
            cases q with
            | inl x => exact tails x z positive
            | inr u =>
                change 0 < D (.inr u.val) (.inr z) at positive
                rw [independent] at positive
                omega
          have receipts := eliminate_colored_incoming D' matching color₁ (hub z) typed (.inl y) c
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at receipts
          change (∑ x : A, if color x = c then D₁ (.inl x) (.inl y) else 0) +
              (∑ u : R, if hub u.val = c then D₁ (.inr u) (.inl y) else 0) =
            ((∑ x : A, if color x = c then D (.inl x) (.inl y) else 0) +
              ∑ u : R, if hub u.val = c then D (.inr u.val) (.inl y) else 0) +
              if hub z = c then D (.inr z) (.inl y) else 0 at receipts
          rw [result.colored, receipts,
            Fintype.sum_eq_add_sum_subtype_ne (fun u => if hub u = c then D (.inr u) (.inl y) else 0) z]
          ac_rfl
        · intro x noAux y
          have noAux₁ : ∀ u : R, D₁ (.inl x) (.inr u) = 0 := by
            intro u
            exact (column u (.inl x)).trans (noAux u.val)
          exact (result.untouched x noAux₁ y).trans
            (eliminate_eq_of_no_incoming D' matching (.inl x) (.inl y) (noAux z))
  exact aux (Fintype.card U) U rfl D hub independent balanced connected tails
theorem eliminate_independent_auxiliaries [Fintype A] [Nonempty A] [Fintype U]
    [DecidableEq U] (D : (A ⊕ U) → (A ⊕ U) → Nat) (old : A → Option U)
    (independent : ∀ u v, D (.inr u) (.inr v) = 0)
    (balanced : ∀ u, (∑ x : A ⊕ U, D x (.inr u)) = ∑ x : A ⊕ U, D (.inr u) x)
    (connected : StronglyConnected (fun x y => 0 < D x y))
    (tails : ∀ x u, 0 < D (.inl x) (.inr u) → old x = some u) :
    ∃ E : A → A → Nat,
      StronglyConnected (fun x y => 0 < E x y) ∧
      (∀ x, (∑ y : A, E x y) = ∑ y : A ⊕ U, D (.inl x) y) ∧
      (∀ u y, (∑ x : A, if old x = some u then E x y else 0) =
        (∑ x : A, if old x = some u then D (.inl x) (.inl y) else 0) + D (.inr u) (.inl y)) ∧
      (∀ x, old x = none → ∀ y, E x y = D (.inl x) (.inl y)) := by
  classical
  have balance : ∀ u, (∑ x : A, D (.inl x) (.inr u)) = ∑ x : A, D (.inr u) (.inl x) := by
    intro u
    have h := balanced u
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simpa only [independent, Finset.sum_const_zero, Nat.add_zero] using h
  obtain ⟨E, result⟩ := eliminate_many_colored D old some independent balance connected tails
  refine ⟨E, result.connected, result.outdegree, ?_, ?_⟩
  · intro u y
    simpa using result.colored y (some u)
  · intro x unselected y
    apply result.untouched x _ y
    intro u
    by_contra nonzero
    have typed := tails x u (Nat.pos_of_ne_zero nonzero)
    rw [unselected] at typed
    cases typed
end Counting.RealizabilityConstruction
end
section
namespace Counting.VistaIsomorphism
open TimingProtocolLocal
theorem occurrences_cast (r a b : Nat) (eq : a = b) (H : FullHistory (r + a)) :
    occurrences r b (cast (congrArg (fun d => FullHistory (r + d)) eq) H) = occurrences r a H := by
  subst b
  rfl
theorem levels_add (r d : Nat) (H : FullHistory (r + d)) :
    levels (r + d) H r = occurrences r d H := by
  unfold levels
  rw [dif_pos (by omega : r ≤ r + d)]
  have h := occurrences_cast r (r + d - r) d (by omega)
    (cast (congrArg FullHistory (Nat.add_sub_of_le (show r ≤ r + d by omega)).symm) H)
  simpa only [cast_cast, cast_eq] using h.symm
@[simp] theorem levels_top (t : Nat) (H : FullHistory t) : levels t H t = {H} :=
  levels_add t 0 H
theorem levels_above (t r : Nat) (H : FullHistory t) (hr : t < r) : levels t H r = ∅ := by
  simp only [levels, dif_neg (by omega : ¬r ≤ t)]
theorem self_mem_levels (t : Nat) (H : FullHistory t) : H ∈ levels t H t := by
  rw [levels_top]
  exact Finset.mem_singleton_self H
theorem levels_succ_of_le (r t : Nat) (H : FullHistory (t + 1)) (hr : r ≤ t) :
    levels (t + 1) H r = levels t H.1 r ∪ H.2.2.toFinset.biUnion (fun h => levels t h r) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact (levels_add r (d + 1) H).trans (congrArg₂ (fun (s u : Finset (FullHistory r)) => s ∪ u)
    (levels_add r d H.1).symm
    (congrArg H.2.2.toFinset.biUnion (funext fun h => (levels_add r d h).symm)))
theorem parent_mem_levels (t : Nat) (H : FullHistory t) (r : Nat)
    (h : FullHistory (r + 1)) (visible : h ∈ levels t H (r + 1)) :
    parent r h ∈ levels t H r := by
  induction t with
  | zero =>
      rw [levels_above 0 (r + 1) H (by omega)] at visible
      exact False.elim (Finset.notMem_empty _ visible)
  | succ t ih =>
      by_cases hrt : r = t
      · subst r
        rw [levels_top, Finset.mem_singleton] at visible
        subst h
        rw [levels_succ_of_le t t H le_rfl]
        exact Finset.mem_union_left _ (self_mem_levels t H.1)
      · have hrt : r + 1 ≤ t := by
          by_contra ht
          rw [levels_above (t + 1) (r + 1) H (by omega)] at visible
          exact Finset.notMem_empty _ visible
        rw [levels_succ_of_le (r + 1) t H hrt] at visible
        rw [levels_succ_of_le r t H (by omega)]
        rcases Finset.mem_union.mp visible with hv | hv
        · exact Finset.mem_union_left _ (ih H.1 hv)
        · obtain ⟨message, hmessage, hv⟩ := Finset.mem_biUnion.mp hv
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨message, hmessage, ih message hv⟩)
theorem message_mem_levels (t : Nat) (H : FullHistory t) (r : Nat)
    (h : FullHistory (r + 1)) (visible : h ∈ levels t H (r + 1))
    (old : FullHistory r) (received : old ∈ h.2.2) : old ∈ levels t H r := by
  induction t with
  | zero =>
      rw [levels_above 0 (r + 1) H (by omega)] at visible
      exact False.elim (Finset.notMem_empty _ visible)
  | succ t ih =>
      by_cases hrt : r = t
      · subst r
        rw [levels_top, Finset.mem_singleton] at visible
        subst h
        rw [levels_succ_of_le t t H le_rfl]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨old, Multiset.mem_toFinset.mpr received, self_mem_levels t old⟩)
      · have hrt : r + 1 ≤ t := by
          by_contra ht
          rw [levels_above (t + 1) (r + 1) H (by omega)] at visible
          exact Finset.notMem_empty _ visible
        rw [levels_succ_of_le (r + 1) t H hrt] at visible
        rw [levels_succ_of_le r t H (by omega)]
        rcases Finset.mem_union.mp visible with hv | hv
        · exact Finset.mem_union_left _ (ih H.1 hv)
        · obtain ⟨message, hmessage, hv⟩ := Finset.mem_biUnion.mp hv
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨message, hmessage, ih message hv⟩)
abbrev Node {t : Nat} (H : FullHistory t) (r : Nat) := {h : FullHistory r // h ∈ levels t H r}
structure Iso {t : Nat} (H K : FullHistory t) where
  equiv : ∀ r, Node H r ≃ Node K r
  input : ∀ r (a : Node H r), TimingProtocolLocal.input r (equiv r a).val = TimingProtocolLocal.input r a.val
  degree : ∀ r (b : Node H (r + 1)), TimingProtocolLocal.degree r (equiv (r + 1) b).val = TimingProtocolLocal.degree r b.val
  parent : ∀ r (a : Node H r) (b : Node H (r + 1)),
    TimingProtocolLocal.parent r b.val = a.val ↔
      TimingProtocolLocal.parent r (equiv (r + 1) b).val = (equiv r a).val
  red : ∀ r (a : Node H r) (b : Node H (r + 1)),
    TimingProtocolLocal.red r (equiv r a).val (equiv (r + 1) b).val = TimingProtocolLocal.red r a.val b.val
  pointed : (equiv t ⟨H, self_mem_levels t H⟩).val = K
def Iso.refl {t : Nat} (H : FullHistory t) : Iso H H where
  equiv := fun _ => Equiv.refl _
  input := fun _ _ => rfl
  degree := fun _ _ => rfl
  parent := fun _ _ _ => Iff.rfl
  red := fun _ _ _ => rfl
  pointed := rfl
theorem Iso.map_eq {t : Nat} {H K : FullHistory t} (I : Iso H K) :
    ∀ r (a : Node H r), (I.equiv r a).val = a.val := by
  intro r
  induction r with
  | zero =>
      intro a
      exact I.input 0 a
  | succ r ih =>
      intro b
      let old : Node H r := ⟨TimingProtocolLocal.parent r b.val, parent_mem_levels t H r b.val b.property⟩
      have hp := (I.parent r old b).mp rfl
      rw [ih old] at hp
      apply Prod.ext hp
      apply Prod.ext (I.degree r b)
      apply Multiset.ext.mpr
      intro a
      by_cases ha : a ∈ levels t H r
      · let old : Node H r := ⟨a, ha⟩
        have hr := I.red r old b
        rw [ih old] at hr
        exact hr
      · have absentH : a ∉ b.val.2.2 := fun received =>
          ha (message_mem_levels t H r b.val b.property a received)
        have absentK : a ∉ (I.equiv (r + 1) b).val.2.2 := by
          intro received
          have visibleK := message_mem_levels t K r (I.equiv (r + 1) b).val
            (I.equiv (r + 1) b).property a received
          obtain ⟨old, hold⟩ := (I.equiv r).surjective ⟨a, visibleK⟩
          have heq : old.val = a := (ih old).symm.trans (congrArg Subtype.val hold)
          exact ha (heq ▸ old.property)
        rw [Multiset.count_eq_zero_of_notMem absentK, Multiset.count_eq_zero_of_notMem absentH]
theorem Iso.history_eq {t : Nat} {H K : FullHistory t} (I : Iso H K) : H = K :=
  (I.map_eq t ⟨H, self_mem_levels t H⟩).symm.trans I.pointed
theorem eq_iff_nonempty_iso {t : Nat} (H K : FullHistory t) : H = K ↔ Nonempty (Iso H K) := by
  constructor
  · intro h
    subst K
    exact ⟨Iso.refl H⟩
  · rintro ⟨I⟩
    exact I.history_eq
theorem actual_history_eq_iff_iso {V W : Type} [Fintype V] [Fintype W]
    (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (labels : V → Bool) (labels' : W → Bool) (t : Nat) (x : V) (y : W) :
    history G labels t x = history H labels' t y ↔
      Nonempty (Iso (history G labels t x) (history H labels' t y)) :=
  eq_iff_nonempty_iso _ _
end Counting.VistaIsomorphism
end
section
namespace Counting.VistaIsomorphism
open DirectedCounting TimingProtocolLocal
abbrev ActualNode {V : Type} [Fintype V] (G : Nat → V → V → Nat) (labels : V → Bool)
    (t : Nat) (observer : V) (r : Nat) :=
  {c : PaperHistory.Node G labels r // r ≤ t ∧ c ∈ CoreTiming.levelsAt G labels t observer r}
variable {V W : Type} [Fintype V] [Fintype W]
variable (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
variable (labels : V → Bool) (labels' : W → Bool) (t : Nat) (x : V) (y : W)
noncomputable def observerNode : ActualNode G labels t x t :=
  ⟨PaperHistory.classOf G labels t x, le_rfl, by
    classical
    unfold CoreTiming.levelsAt visibleNodes
    rw [Nat.sub_self]
    exact Finset.mem_image.mpr ⟨x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, TemporalReach.zero⟩, rfl⟩⟩
noncomputable def actualToCanonical (r : Nat) (a : ActualNode G labels t x r) :
    Node (history G labels t x) r :=
  ⟨nodeHistory G labels r a.val, by
    rw [levels_eq_image G labels t r a.property.1 x]
    exact Finset.mem_image.mpr ⟨a.val, a.property.2, rfl⟩⟩
theorem actualToCanonical_bijective (r : Nat) : Function.Bijective (actualToCanonical G labels t x r) := by
  constructor
  · intro a b eq
    exact Subtype.ext (nodeHistory_injective G labels r (congrArg Subtype.val eq))
  · rintro ⟨h, hvisible⟩
    have visible := hvisible
    have hr : r ≤ t := by
      by_contra ht
      rw [levels_above t r _ (by omega)] at visible
      exact Finset.notMem_empty _ visible
    rw [levels_eq_image G labels t r hr x] at visible
    obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp visible
    exact ⟨⟨c, hr, hc⟩, Subtype.ext heq⟩
noncomputable def actualNodeEquiv (r : Nat) : ActualNode G labels t x r ≃ Node (history G labels t x) r :=
  Equiv.ofBijective (actualToCanonical G labels t x r) (actualToCanonical_bijective G labels t x r)
@[simp] theorem actualNodeEquiv_val (r : Nat) (a : ActualNode G labels t x r) :
    (actualNodeEquiv G labels t x r a).val = nodeHistory G labels r a.val := rfl
@[simp] theorem actualNodeEquiv_symm_val (r : Nat) (a : Node (history G labels t x) r) :
    nodeHistory G labels r ((actualNodeEquiv G labels t x r).symm a).val = a.val :=
  congrArg Subtype.val ((actualNodeEquiv G labels t x r).apply_symm_apply a)
@[simp] theorem actualNodeEquiv_observer : actualNodeEquiv G labels t x t (observerNode G labels t x) =
    ⟨history G labels t x, self_mem_levels t _⟩ := by
  apply Subtype.ext
  exact nodeHistory_classOf G labels t x
structure ActualIso where
  equiv : ∀ r, ActualNode G labels t x r ≃ ActualNode H labels' t y r
  input : ∀ r (a : ActualNode G labels t x r),
    PaperHistory.label H labels' r (equiv r a).val = PaperHistory.label G labels r a.val
  degree : ∀ r (b : ActualNode G labels t x (r + 1)),
    PaperHistory.outdegreeLabel H labels' r (equiv (r + 1) b).val = PaperHistory.outdegreeLabel G labels r b.val
  parent : ∀ r (a : ActualNode G labels t x r) (b : ActualNode G labels t x (r + 1)),
    PaperHistory.parent G labels r b.val = a.val ↔
      PaperHistory.parent H labels' r (equiv (r + 1) b).val = (equiv r a).val
  red : ∀ r (a : ActualNode G labels t x r) (b : ActualNode G labels t x (r + 1)),
    PaperHistory.redMultiplicity H labels' r (equiv r a).val (equiv (r + 1) b).val =
      PaperHistory.redMultiplicity G labels r a.val b.val
  pointed : (equiv t (observerNode G labels t x)).val = PaperHistory.classOf H labels' t y
noncomputable def Iso.actualEquiv (I : Iso (history G labels t x) (history H labels' t y)) (r : Nat) :
    ActualNode G labels t x r ≃ ActualNode H labels' t y r :=
  (actualNodeEquiv G labels t x r).trans ((I.equiv r).trans (actualNodeEquiv H labels' t y r).symm)
theorem Iso.actualEquiv_history (I : Iso (history G labels t x) (history H labels' t y))
    (r : Nat) (a : ActualNode G labels t x r) :
    nodeHistory H labels' r ((I.actualEquiv G H labels labels' t x y r) a).val =
      (I.equiv r (actualNodeEquiv G labels t x r a)).val :=
  actualNodeEquiv_symm_val H labels' t y r _
noncomputable def Iso.toActual (I : Iso (history G labels t x) (history H labels' t y)) :
    ActualIso G H labels labels' t x y where
  equiv := I.actualEquiv G H labels labels' t x y
  input := by
    intro r a
    have h := I.input r (actualNodeEquiv G labels t x r a)
    rw [← I.actualEquiv_history G H labels labels' t x y r a] at h
    simpa only [actualNodeEquiv_val, nodeHistory_input] using h
  degree := by
    intro r b
    have h := I.degree r (actualNodeEquiv G labels t x (r + 1) b)
    rw [← I.actualEquiv_history G H labels labels' t x y (r + 1) b] at h
    simpa only [actualNodeEquiv_val, nodeHistory_degree] using h
  parent := by
    intro r a b
    have h := I.parent r (actualNodeEquiv G labels t x r a) (actualNodeEquiv G labels t x (r + 1) b)
    rw [← I.actualEquiv_history G H labels labels' t x y r a,
      ← I.actualEquiv_history G H labels labels' t x y (r + 1) b] at h
    simpa only [actualNodeEquiv_val, nodeHistory_parent,
      (nodeHistory_injective G labels r).eq_iff, (nodeHistory_injective H labels' r).eq_iff] using h
  red := by
    intro r a b
    have h := I.red r (actualNodeEquiv G labels t x r a) (actualNodeEquiv G labels t x (r + 1) b)
    rw [← I.actualEquiv_history G H labels labels' t x y r a,
      ← I.actualEquiv_history G H labels labels' t x y (r + 1) b] at h
    simpa only [actualNodeEquiv_val, nodeHistory_red] using h
  pointed := by
    apply nodeHistory_injective H labels' t
    rw [I.actualEquiv_history G H labels labels' t x y, actualNodeEquiv_observer,
      nodeHistory_classOf]
    exact I.pointed
noncomputable def ActualIso.canonicalEquiv (I : ActualIso G H labels labels' t x y) (r : Nat) :
    Node (history G labels t x) r ≃ Node (history H labels' t y) r :=
  (actualNodeEquiv G labels t x r).symm.trans ((I.equiv r).trans (actualNodeEquiv H labels' t y r))
theorem ActualIso.canonicalEquiv_val (I : ActualIso G H labels labels' t x y)
    (r : Nat) (a : Node (history G labels t x) r) :
    (I.canonicalEquiv G H labels labels' t x y r a).val =
      nodeHistory H labels' r (I.equiv r ((actualNodeEquiv G labels t x r).symm a)).val := rfl
noncomputable def ActualIso.toCanonical (I : ActualIso G H labels labels' t x y) :
    Iso (history G labels t x) (history H labels' t y) where
  equiv := I.canonicalEquiv G H labels labels' t x y
  input := by
    intro r a
    rw [I.canonicalEquiv_val, nodeHistory_input, I.input, ← nodeHistory_input,
      actualNodeEquiv_symm_val]
  degree := by
    intro r b
    rw [I.canonicalEquiv_val, nodeHistory_degree, I.degree, ← nodeHistory_degree,
      actualNodeEquiv_symm_val]
  parent := by
    intro r a b
    have h := I.parent r ((actualNodeEquiv G labels t x r).symm a)
      ((actualNodeEquiv G labels t x (r + 1)).symm b)
    rw [← (nodeHistory_injective G labels r).eq_iff,
      ← (nodeHistory_injective H labels' r).eq_iff,
      ← nodeHistory_parent, ← nodeHistory_parent,
      actualNodeEquiv_symm_val, actualNodeEquiv_symm_val] at h
    exact h
  red := by
    intro r a b
    rw [I.canonicalEquiv_val, I.canonicalEquiv_val, nodeHistory_red, I.red,
      ← nodeHistory_red, actualNodeEquiv_symm_val, actualNodeEquiv_symm_val]
  pointed := by
    rw [I.canonicalEquiv_val]
    have obs := (actualNodeEquiv G labels t x t).symm_apply_apply (observerNode G labels t x)
    rw [actualNodeEquiv_observer] at obs
    rw [obs, I.pointed, nodeHistory_classOf]
theorem actual_history_eq_iff_actualIso :
    history G labels t x = history H labels' t y ↔ Nonempty (ActualIso G H labels labels' t x y) := by
  constructor
  · intro eq
    obtain ⟨I⟩ := (eq_iff_nonempty_iso _ _).mp eq
    exact ⟨I.toActual G H labels labels' t x y⟩
  · rintro ⟨I⟩
    exact (I.toCanonical G H labels labels' t x y).history_eq
theorem ActualIso.same_protocol_status (I : ActualIso G H labels labels' t x y)
    {State : Type} (P : Protocol State) (ell : Nat) :
    P.trace ell G labels t x = P.trace ell H labels' t y :=
  P.same_history_same_status ell G H labels labels' t x y
    ((I.toCanonical G H labels labels' t x y).history_eq)
end Counting.VistaIsomorphism
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityConstruction
open DirectedCounting
variable {A : Type} [Fintype A]
noncomputable def taggedIncoming {C : Type} (edge : A → A → Nat)
    (tag : A → Option C) (c : C) (a : A) : Nat := by
  classical
  exact ∑ b : A, if tag b = some c then edge b a else 0
theorem selected_histories (G : Nat → A → A → Nat) (leader : A → Bool)
    (tag : ∀ r, A → Option (FullHistory r)) (t : Nat)
    (initial : ∀ a h, tag 0 a = some h → leader a = h)
    (nested : ∀ r, r < t → ∀ a (v : FullHistory (r + 1)),
      tag (r + 1) a = some v → tag r a = some v.1)
    (degrees : ∀ r, r < t → ∀ a (v : FullHistory (r + 1)),
      tag (r + 1) a = some v → (∑ b : A, G (r + 1) a b) = v.2.1)
    (receipts : ∀ r, r < t → ∀ a (v : FullHistory (r + 1)),
      tag (r + 1) a = some v → ∀ u : FullHistory r,
      taggedIncoming (G (r + 1)) (tag r) u a = v.2.2.count u)
    (exclude : ∀ r, r < t → ∀ a (v : FullHistory (r + 1)),
      tag (r + 1) a = some v → ∀ b, tag r b = none → G (r + 1) b a = 0) :
    ∀ r, r ≤ t → ∀ a h, tag r a = some h → history G leader r a = h := by
  classical
  intro r
  induction r with
  | zero => intro _ a h selected; exact initial a h selected
  | succ r ih =>
    intro bound a v selected
    have before : r < t := by omega
    apply Prod.ext (ih (by omega) a v.1 (nested r before a v selected))
    apply Prod.ext (degrees r before a v selected)
    apply Multiset.ext.mpr
    intro u
    change (incoming (G (r + 1)) (history G leader r) a).count u = _
    rw [count_incoming, ← receipts r before a v selected u]
    unfold taggedIncoming
    apply Finset.sum_congr rfl
    intro b _
    cases ht : tag r b with
    | none => simp [exclude r before a v selected b ht]
    | some w =>
      have hist := ih (by omega) b w ht
      simp only [hist, Option.some.injEq]
noncomputable def extendPrefix (t : Nat) (G : Nat → A → A → Nat) : Nat → A → A → Nat :=
  fun r a b => if r ≤ t then G r a b else 1
omit [Fintype A] in
theorem extendPrefix_eq (t : Nat) (G : Nat → A → A → Nat) (r : Nat) (within : r ≤ t) :
    extendPrefix t G r = G r := by
  funext a b
  simp only [extendPrefix, if_pos within]
theorem extendPrefix_history (t : Nat) (G : Nat → A → A → Nat) (leader : A → Bool)
    (r : Nat) (within : r ≤ t) (a : A) :
    history (extendPrefix t G) leader r a = history G leader r a := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    have previous : history (extendPrefix t G) leader r = history G leader r :=
      funext (ih (by omega))
    simp only [history, extendPrefix_eq t G (r + 1) within, previous]
theorem extendPrefix_admissible (t : Nat) (G : Nat → A → A → Nat) (leader : A → Bool)
    (ell : Nat) (positive : 0 < ell) (leaders : leaderCount leader = ell)
    (connected : ∀ r, 0 < r → r ≤ t → StronglyConnected (fun a b => 0 < G r a b)) :
    Admissible ell (extendPrefix t G) leader where
  positive := positive
  leaders := leaders
  connected := by
    intro r hr
    by_cases within : r ≤ t
    · rw [extendPrefix_eq t G r within]
      exact connected r hr within
    · intro a b
      exact Relation.ReflTransGen.single (by simp [extendPrefix, within])
end Counting.RealizabilityConstruction
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityConstruction.RoundData
open DirectedCounting
variable {A U W : Type*} [Fintype A] [Nonempty A] [Fintype U]
    [Nonempty U] [DecidableEq U] [Nonempty W] (d : RoundData A U W)
theorem physical_round_exists (balance : d.Balanced)
    (newNonempty : ∀ v, ∃ a, d.new a = some v)
    (connected : StronglyConnected d.typeArc) :
    ∃ E : A → A → Nat,
      StronglyConnected (fun x y => 0 < E x y) ∧
      (∀ a v, d.new a = some v → (∑ b : A, E a b) = d.degree v) ∧
      (∀ a v, d.new a = some v → ∀ u,
        (∑ b : A, if d.old b = some u then E b a else 0) = d.red u v) ∧
      (∀ a v, d.new a = some v → ∀ b, d.old b = none → E b a = 0) := by
  classical
  obtain ⟨E, sc, degrees, receipts, untouched⟩ := eliminate_independent_auxiliaries
    d.expanded d.old d.expanded_aux_loopless (d.expanded_balanced balance)
    (d.expanded_connected newNonempty connected) d.expanded_tails_typed
  refine ⟨E, sc, ?_, ?_, ?_⟩
  · intro a v selected
    exact (degrees a).trans (d.expanded_selected_outdegree a v selected)
  · intro a v selected u
    rw [receipts u a, d.expanded_selected_receipt u a v selected]
    have zero : ∀ b, d.expanded (.inl b) (.inl a) = 0 := by
      intro b
      simp [expanded, outsideArc, selected]
    simp only [zero, ite_self, Finset.sum_const_zero, Nat.zero_add]
  · intro a v selected b old
    rw [untouched b old a]
    simp [expanded, outsideArc, selected]
end Counting.RealizabilityConstruction.RoundData
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal RealizabilityConstruction
variable {ell N t : Nat} {H : FullHistory t} {k : Counts}
structure RealizingRound (cert : Certificate ell N t H k) (r : Nat)
    (E : CountAllocation.Population N ell → CountAllocation.Population N ell → Nat) : Prop where
  connected : StronglyConnected (fun a b => 0 < E a b)
  degrees : ∀ a v, cert.tag (r + 1) a = some v → (∑ b, E a b) = degree r v.val
  receipts : ∀ a v, cert.tag (r + 1) a = some v → ∀ u,
    taggedIncoming E (cert.tag r) u a = red r u.val v.val
  exclude : ∀ a v, cert.tag (r + 1) a = some v → ∀ b, cert.tag r b = none → E b a = 0
theorem Certificate.round_exists (cert : Certificate ell N t H k) (r : Nat)
    (before : r < t) (many : 1 < N) : ∃ E, RealizingRound cert r E := by
  classical
  letI : Nonempty (CountAllocation.Population N ell) := ⟨⟨true, ⟨0, cert.leaders_positive⟩⟩⟩
  letI : Nonempty (VisibleNode (levels t H) r) :=
    ⟨⟨(levels_nonempty (H := H) r (by omega)).choose, (levels_nonempty (H := H) r (by omega)).choose_spec⟩⟩
  letI : Nonempty (VisibleNode (levels t H) (r + 1)) :=
    ⟨⟨(levels_nonempty (H := H) (r + 1) (by omega)).choose,
      (levels_nonempty (H := H) (r + 1) (by omega)).choose_spec⟩⟩
  obtain ⟨E, sc, deg, rec, exc⟩ := (cert.roundData r).physical_round_exists
    (cert.round_balanced r before) (cert.new_type_represented r before) (cert.type_connected r before many)
  refine ⟨E, sc, deg, ?_, exc⟩
  intro a v selected u
  have h := rec a v selected u
  unfold taggedIncoming
  convert h using 1
  · apply Finset.sum_congr rfl
    intro b _
    by_cases hb : cert.tag r b = some u <;> simp [Certificate.roundData, hb]
  · rfl
noncomputable def Certificate.historyTag (cert : Certificate ell N t H k) (r : Nat)
    (a : CountAllocation.Population N ell) : Option (FullHistory r) :=
  (cert.tag r a).map Subtype.val
theorem Certificate.historyTag_some (cert : Certificate ell N t H k) (r : Nat)
    (a : CountAllocation.Population N ell) (h : FullHistory r)
    (selected : cert.historyTag r a = some h) :
    ∃ u, cert.tag r a = some u ∧ u.val = h := by
  cases ht : cert.tag r a with
  | none => simp [Certificate.historyTag, ht] at selected
  | some u =>
    exact ⟨u, rfl, by simpa [Certificate.historyTag, ht] using selected⟩
theorem Certificate.historyTag_none_iff (cert : Certificate ell N t H k) (r : Nat)
    (a : CountAllocation.Population N ell) : cert.historyTag r a = none ↔ cert.tag r a = none := by
  cases ht : cert.tag r a <;> simp [Certificate.historyTag, ht]
noncomputable def Certificate.chosenRound (cert : Certificate ell N t H k)
    (rounds : ∀ r, r < t → ∃ E, RealizingRound cert r E) (r : Nat) :
    CountAllocation.Population N ell → CountAllocation.Population N ell → Nat :=
  if before : r < t then Classical.choose (rounds r before) else fun _ _ => 1
theorem Certificate.chosenRound_spec (cert : Certificate ell N t H k)
    (rounds : ∀ r, r < t → ∃ E, RealizingRound cert r E) (r : Nat) (before : r < t) :
    RealizingRound cert r (cert.chosenRound rounds r) := by
  unfold Certificate.chosenRound
  rw [dif_pos before]
  exact Classical.choose_spec (rounds r before)
noncomputable def Certificate.realizingNetwork (cert : Certificate ell N t H k)
    (rounds : ∀ r, r < t → ∃ E, RealizingRound cert r E) :
    Nat → CountAllocation.Population N ell → CountAllocation.Population N ell → Nat
  | 0 => fun _ _ => 1
  | r + 1 => cert.chosenRound rounds r
theorem Certificate.realizing_history (cert : Certificate ell N t H k)
    (rounds : ∀ r, r < t → ∃ E, RealizingRound cert r E) :
    ∀ r, r ≤ t → ∀ a h, cert.historyTag r a = some h →
      history (cert.realizingNetwork rounds) (CountAllocation.populationLeader N ell) r a = h := by
  classical
  apply selected_histories
  · intro a h selected
    obtain ⟨u, tagged, eq⟩ := cert.historyTag_some 0 a h selected
    exact (cert.group_label 0 u a ((cert.tag_some_iff 0 a u).mp tagged)).trans eq
  · intro r _ a v selected
    obtain ⟨u, tagged, rfl⟩ := cert.historyTag_some (r + 1) a v selected
    simp only [Certificate.historyTag, cert.tag_nested r a u tagged, Option.map_some]
    rfl
  · intro r before a v selected
    obtain ⟨u, tagged, rfl⟩ := cert.historyTag_some (r + 1) a v selected
    exact (cert.chosenRound_spec rounds r before).degrees a u tagged
  · intro r before a v selected h
    obtain ⟨v, tagged, rfl⟩ := cert.historyTag_some (r + 1) a v selected
    have spec := cert.chosenRound_spec rounds r before
    by_cases visible : h ∈ levels t H r
    · let u : VisibleNode (levels t H) r := ⟨h, visible⟩
      have same : taggedIncoming (cert.realizingNetwork rounds (r + 1)) (cert.historyTag r) h a =
          taggedIncoming (cert.chosenRound rounds r) (cert.tag r) u a := by
        unfold taggedIncoming
        apply Finset.sum_congr rfl
        intro b _
        cases hb : cert.tag r b with
        | none => simp [Certificate.historyTag, hb]
        | some w =>
          simp only [Certificate.historyTag, hb, Option.map_some, Option.some.injEq, Subtype.ext_iff]
          rfl
      exact same.trans (spec.receipts a v tagged u)
    · have absent : h ∉ v.val.2.2 := by
        intro member
        exact visible (VistaIsomorphism.message_mem_levels t H r v.val v.property h member)
      rw [Multiset.count_eq_zero.mpr absent]
      unfold taggedIncoming
      apply Finset.sum_eq_zero
      intro b _
      have ht : cert.historyTag r b ≠ some h := by
        intro hh
        obtain ⟨u, _, eq⟩ := cert.historyTag_some r b h hh
        exact visible (eq ▸ u.property)
      simp only [if_neg ht]
  · intro r before a v selected b outside
    obtain ⟨u, tagged, _⟩ := cert.historyTag_some (r + 1) a v selected
    exact (cert.chosenRound_spec rounds r before).exclude a u tagged b
      ((cert.historyTag_none_iff r b).mp outside)
theorem Certificate.realization_of_rounds (cert : Certificate ell N t H k)
    (rounds : ∀ r, r < t → ∃ E, RealizingRound cert r E) :
    ∃ G : Nat → CountAllocation.Population N ell → CountAllocation.Population N ell → Nat,
      Admissible ell G (CountAllocation.populationLeader N ell) ∧
      ∃ a, history G (CountAllocation.populationLeader N ell) t a = H := by
  classical
  refine ⟨cert.realizingNetwork rounds, ?_, ?_⟩
  · refine ⟨cert.leaders_positive, CountAllocation.population_leaders N ell, ?_⟩
    intro r positive
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    by_cases before : r < t
    · exact (cert.chosenRound_spec rounds r before).connected
    · intro a b
      exact Relation.ReflTransGen.single (by simp [Certificate.realizingNetwork, Certificate.chosenRound, before])
  · let u : VisibleNode (levels t H) t := ⟨H, VistaIsomorphism.self_mem_levels t H⟩
    obtain ⟨a, ha⟩ := cert.group_nonempty t le_rfl u
    refine ⟨a, cert.realizing_history rounds t le_rfl a H ?_⟩
    simp only [Certificate.historyTag, (cert.tag_some_iff t a u).mpr ha, Option.map_some]
    rfl
theorem Certificate.realization_of_many (cert : Certificate ell N t H k) (many : 1 < N) :
    ∃ G : Nat → CountAllocation.Population N ell → CountAllocation.Population N ell → Nat,
      Admissible ell G (CountAllocation.populationLeader N ell) ∧
      ∃ a, history G (CountAllocation.populationLeader N ell) t a = H :=
  cert.realization_of_rounds (fun r before => cert.round_exists r before many)
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal VistaIsomorphism
theorem blackAncestor_mem_occurrences (r d : Nat) (H : FullHistory (r + d)) :
    blackAncestor r d H ∈ occurrences r d H := by
  induction d with
  | zero => exact Finset.mem_singleton_self H
  | succ d ih => exact Finset.mem_union_left _ (ih H.1)
theorem ancestor_mem_levels (r t : Nat) (H : FullHistory t) (within : r ≤ t) :
    ancestor r t H ∈ levels t H r := by
  unfold ancestor levels
  rw [dif_pos within, dif_pos within]
  exact blackAncestor_mem_occurrences r (t - r) _
theorem ancestor_self (t : Nat) (H : FullHistory t) : ancestor t t H = H := by
  have h := ancestor_mem_levels t t H le_rfl
  rw [levels_top] at h
  exact Finset.mem_singleton.mp h
variable {ell t : Nat} {H : FullHistory t} {k : Counts}
theorem Certificate.singleton_leaders (cert : Certificate ell 1 t H k) : ell = 1 := by
  have := cert.leaders_positive
  have := cert.order_ge_leaders
  omega
theorem Certificate.singleton_count (cert : Certificate ell 1 t H k) (r : Nat)
    (within : r ≤ t) (v : FullHistory r) (visible : v ∈ levels t H r) : k r v = 1 := by
  have lower := cert.positive r within v visible
  have upper := cert.count_le_order r ⟨v, visible⟩
  change k r v ≤ 1 at upper
  omega
theorem Certificate.singleton_level (cert : Certificate ell 1 t H k) (r : Nat) (within : r ≤ t) :
    levels t H r = {ancestor r t H} := by
  classical
  have cardinal : (levels t H r).card ≤ 1 := by
    calc
      (levels t H r).card = ∑ v ∈ levels t H r, k r v := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl (fun v hv => (cert.singleton_count r within v hv).symm)
      _ ≤ 1 := cert.selected_total_le r
  have member := ancestor_mem_levels r t H within
  ext v
  constructor
  · intro hv
    exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp cardinal) v hv (ancestor r t H) member)
  · intro hv
    simpa only [Finset.mem_singleton.mp hv] using member
theorem Certificate.singleton_parent (cert : Certificate ell 1 t H k) (r : Nat) (before : r < t) :
    parent r (ancestor (r + 1) t H) = ancestor r t H := by
  have visible := cert.parent_visible r before _ (ancestor_mem_levels (r + 1) t H (by omega))
  rw [cert.singleton_level r (by omega)] at visible
  exact Finset.mem_singleton.mp visible
theorem Certificate.singleton_hidden (cert : Certificate ell 1 t H k) (r : Nat) (before : r < t) :
    hidden 1 (levels t H) k r = 0 := by
  unfold hidden
  rw [cert.singleton_level (r + 1) (by omega)]
  simp only [Finset.sum_singleton,
    cert.singleton_count (r + 1) (by omega) _ (ancestor_mem_levels (r + 1) t H (by omega)), Nat.sub_self]
theorem Certificate.singleton_degree_count (cert : Certificate ell 1 t H k) (r : Nat) (before : r < t) :
    degree r (ancestor (r + 1) t H) = red r (ancestor r t H) (ancestor (r + 1) t H) := by
  have nextCount := cert.singleton_count (r + 1) (by omega) _ (ancestor_mem_levels (r + 1) t H (by omega))
  have h := cert.balance_full r before (cert.singleton_hidden r before)
    (ancestor r t H) (ancestor_mem_levels r t H (by omega))
  simpa only [supply, demand, children, cert.singleton_level (r + 1) (by omega),
    Finset.filter_singleton, cert.singleton_parent r before, if_true,
    Finset.sum_singleton, nextCount, Nat.one_mul] using h
theorem Certificate.singleton_messages (cert : Certificate ell 1 t H k) (r : Nat) (before : r < t) :
    (ancestor (r + 1) t H).2.2 =
      Multiset.replicate (degree r (ancestor (r + 1) t H)) (ancestor r t H) := by
  classical
  apply Multiset.ext.mpr
  intro u
  by_cases hu : u = ancestor r t H
  · subst u
    rw [Multiset.count_replicate_self]
    exact (cert.singleton_degree_count r before).symm
  · have absent : u ∉ (ancestor (r + 1) t H).2.2 := by
      intro received
      have visible := message_mem_levels t H r (ancestor (r + 1) t H)
        (ancestor_mem_levels (r + 1) t H (by omega)) u received
      rw [cert.singleton_level r (by omega), Finset.mem_singleton] at visible
      exact hu visible
    rw [Multiset.count_eq_zero_of_notMem absent, Multiset.count_replicate, if_neg (Ne.symm hu)]
theorem Certificate.singleton_input (cert : Certificate ell 1 t H k) : ancestor 0 t H = true := by
  have visible := ancestor_mem_levels 0 t H (Nat.zero_le _)
  cases hv : ancestor 0 t H with
  | true => rfl
  | false =>
      have positive := cert.positive 0 (Nat.zero_le _) false (hv ▸ visible)
      have bound := cert.initial_nonleaders
      rw [cert.singleton_leaders] at bound
      change (if (false : FullHistory 0) ∈ levels t H 0 then k 0 false else 0) ≤ 1 - 1 at bound
      rw [if_pos (hv ▸ visible)] at bound
      omega
def singletonNetwork (t : Nat) (H : FullHistory t) : Nat → Unit → Unit → Nat
  | 0, _, _ => 0
  | r + 1, _, _ => degree r (ancestor (r + 1) t H)
theorem Certificate.singleton_histories (cert : Certificate ell 1 t H k) :
    ∀ r, r ≤ t → history (singletonNetwork t H) (fun _ => true) r () = ancestor r t H := by
  intro r
  induction r with
  | zero => intro _; exact cert.singleton_input.symm
  | succ r ih =>
      intro within
      have before : r < t := by omega
      have previous := ih (by omega)
      change (history (singletonNetwork t H) (fun _ => true) r (),
        ∑ b : Unit, singletonNetwork t H (r + 1) () b,
        incoming (singletonNetwork t H (r + 1)) (history (singletonNetwork t H) (fun _ => true) r) ()) =
          ancestor (r + 1) t H
      apply Prod.ext (previous.trans (cert.singleton_parent r before).symm)
      apply Prod.ext
      · change (∑ _b : Unit, degree r (ancestor (r + 1) t H)) = degree r (ancestor (r + 1) t H)
        simp
      · rw [cert.singleton_messages r before]
        simp only [incoming, Fintype.sum_unique]
        exact congrArg (Multiset.replicate (degree r (ancestor (r + 1) t H))) previous
theorem Certificate.singleton_realization (cert : Certificate ell 1 t H k) :
    ∃ G : Nat → Unit → Unit → Nat,
      Admissible ell G (fun _ => true) ∧ history G (fun _ => true) t () = H := by
  refine ⟨singletonNetwork t H, ?_, ?_⟩
  · constructor
    · exact cert.leaders_positive
    · rw [cert.singleton_leaders]
      simp [leaderCount]
    · intro _ _ a b
      have eq : a = b := Subsingleton.elim _ _
      subst b
      exact Relation.ReflTransGen.refl
  · exact (cert.singleton_histories t le_rfl).trans (ancestor_self t H)
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting PaperHistory
open TimingProtocolLocal
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool) (t : ℕ) (observer : V)
noncomputable def supportAt (r : ℕ) : Finset V := causalSupport G r (t - r) observer
noncomputable def selectedGroup (r : ℕ) (H : FullHistory r) : Finset V := by
  classical
  exact (supportAt G t observer r).filter (fun v => history G leader r v = H)
noncomputable def selectedCounts : Counts := fun r H => (selectedGroup G leader t observer r H).card
theorem actual_levels_eq_support_image (r : ℕ) (within : r ≤ t) :
    levels t (history G leader t observer) r =
      (supportAt G t observer r).image (history G leader r) := by
  rw [levels_eq_image G leader t r within observer]
  change ((supportAt G t observer r).image (classOf G leader r)).image (nodeHistory G leader r) = _
  rw [Finset.image_image]
  congr 1
  funext v
  exact nodeHistory_classOf G leader r v
theorem selected_history_visible (r : ℕ) (within : r ≤ t) (v : V)
    (selected : v ∈ supportAt G t observer r) :
    history G leader r v ∈ levels t (history G leader t observer) r := by
  rw [actual_levels_eq_support_image G leader t observer r within]
  exact Finset.mem_image.mpr ⟨v, selected, rfl⟩
theorem selectedCounts_positive_iff (r : ℕ) (within : r ≤ t) (H : FullHistory r) :
    0 < selectedCounts G leader t observer r H ↔ H ∈ levels t (history G leader t observer) r := by
  classical
  rw [selectedCounts, Finset.card_pos, actual_levels_eq_support_image G leader t observer r within]
  simp only [selectedGroup, Finset.Nonempty, Finset.mem_filter, Finset.mem_image]
theorem supportAt_nested (r : ℕ) (before : r < t) :
    supportAt G t observer (r + 1) ⊆ supportAt G t observer r := by
  have heq : t - (r + 1) + 1 = t - r := by omega
  simpa only [supportAt, heq] using causalSupport_backward_subset G r (t - (r + 1)) observer
theorem no_incoming_from_unselected (r : ℕ) (before : r < t) (a b : V)
    (outside : a ∉ supportAt G t observer r) (selected : b ∈ supportAt G t observer (r + 1)) :
    G (r + 1) a b = 0 := by
  have heq : t - (r + 1) + 1 = t - r := by omega
  by_contra hnonzero
  apply outside
  have member := (mem_causalSupport_succ G r (t - (r + 1)) observer a).mpr
    (Or.inr ⟨b, selected, Nat.pos_of_ne_zero hnonzero⟩)
  simpa only [supportAt, heq] using member
theorem actual_parent_visible (r : ℕ) (before : r < t) (H : FullHistory (r + 1))
    (visible : H ∈ levels t (history G leader t observer) (r + 1)) :
    TimingProtocolLocal.parent r H ∈ levels t (history G leader t observer) r := by
  rw [actual_levels_eq_support_image G leader t observer (r + 1) (by omega)] at visible
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp visible
  exact selected_history_visible G leader t observer r (by omega) a (supportAt_nested G t observer r before ha)
theorem selectedCounts_total (r : ℕ) (within : r ≤ t) :
    (∑ H ∈ levels t (history G leader t observer) r, selectedCounts G leader t observer r H) =
      (supportAt G t observer r).card := by
  exact (Finset.card_eq_sum_card_fiberwise (selected_history_visible G leader t observer r within)).symm
theorem selectedCounts_sum (r : ℕ) (nodes : Finset (FullHistory r)) (f : FullHistory r → ℕ) :
    (∑ H ∈ nodes, selectedCounts G leader t observer r H * f H) =
      ∑ a ∈ (supportAt G t observer r).filter (fun a => history G leader r a ∈ nodes), f (history G leader r a) := by
  calc
    _ = ∑ H ∈ nodes, ∑ a ∈ (supportAt G t observer r).filter (fun a => history G leader r a = H),
        f (history G leader r a) := by
      apply Finset.sum_congr rfl
      intro H _
      symm
      calc
        _ = ∑ _a ∈ (supportAt G t observer r).filter (fun a => history G leader r a = H), f H := by
          exact Finset.sum_congr rfl (fun a ha => congrArg f (Finset.mem_filter.mp ha).2)
        _ = _ := by simp [selectedCounts, selectedGroup]
    _ = _ := Finset.sum_fiberwise_eq_sum_filter _ nodes (history G leader r) _
noncomputable def retainedGroup (r : ℕ) (H : FullHistory r) : Finset V := by
  classical
  exact (supportAt G t observer (r + 1)).filter (fun v => history G leader r v = H)
theorem retainedGroup_subset (r : ℕ) (before : r < t) (H : FullHistory r) :
    retainedGroup G leader t observer r H ⊆ selectedGroup G leader t observer r H := by
  intro a ha
  obtain ⟨hselected, hhistory⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨supportAt_nested G t observer r before hselected, hhistory⟩
theorem childCount_eq_retained_card (r : ℕ) (before : r < t) (H : FullHistory r) :
    childCount (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H =
      (retainedGroup G leader t observer r H).card := by
  classical
  unfold childCount
  rw [show (∑ v ∈ children (levels t (history G leader t observer)) r H,
      selectedCounts G leader t observer (r + 1) v) =
      ((supportAt G t observer (r + 1)).filter (fun a => history G leader (r + 1) a ∈
        children (levels t (history G leader t observer)) r H)).card from
    Finset.sum_card_fiberwise_eq_card_filter _ _ (history G leader (r + 1))]
  congr 1
  ext a
  simp only [Finset.mem_filter, children, retainedGroup]
  constructor
  · rintro ⟨ha, _, heq⟩
    exact ⟨ha, heq⟩
  · rintro ⟨ha, heq⟩
    exact ⟨ha, selected_history_visible G leader t observer (r + 1) (by omega) a ha, heq⟩
theorem selectedCounts_refinement (r : ℕ) (before : r < t) (H : FullHistory r) :
    childCount (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H ≤
      selectedCounts G leader t observer r H := by
  rw [childCount_eq_retained_card G leader t observer r before]
  exact Finset.card_le_card (retainedGroup_subset G leader t observer r before H)
theorem leaving_eq_difference_card [DecidableEq V] (r : ℕ) (before : r < t) (H : FullHistory r) :
    leaving (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H =
      ((selectedGroup G leader t observer r H) \ (retainedGroup G leader t observer r H)).card := by
  classical
  rw [Finset.card_sdiff_of_subset (retainedGroup_subset G leader t observer r before H)]
  exact congrArg (selectedCounts G leader t observer r H - ·) (childCount_eq_retained_card G leader t observer r before H)
theorem no_leaving_iff_groups_eq (r : ℕ) (before : r < t) (H : FullHistory r) :
    leaving (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H = 0 ↔
      retainedGroup G leader t observer r H = selectedGroup G leader t observer r H := by
  have subset := retainedGroup_subset G leader t observer r before H
  unfold leaving
  rw [childCount_eq_retained_card G leader t observer r before]
  change (selectedGroup G leader t observer r H).card - (retainedGroup G leader t observer r H).card = 0 ↔ _
  constructor
  · intro hz
    exact Finset.eq_of_subset_of_card_le subset (Nat.sub_eq_zero_iff_le.mp hz)
  · intro heq
    rw [heq, Nat.sub_self]
theorem selectedCounts_bottom : selectedCounts G leader t observer t (history G leader t observer) = 1 := by
  classical
  change ((supportAt G t observer t).filter (fun v => history G leader t v = history G leader t observer)).card = 1
  have hs : supportAt G t observer t = {observer} := by simp [supportAt]
  rw [hs]
  rw [Finset.filter_eq_self.mpr (by intro a ha; rw [Finset.mem_singleton.mp ha])]
  exact Finset.card_singleton _
theorem initialCount_bound (b : Bool) :
    initialCount (levels t (history G leader t observer)) (selectedCounts G leader t observer) b ≤
      (Finset.univ.filter (fun v => leader v = b)).card := by
  classical
  unfold initialCount
  split
  · apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
  · exact Nat.zero_le _
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool) (t : ℕ) (observer : V)
theorem selected_supply (r : ℕ) (before : r < t) (H : FullHistory r) :
    supply (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H =
      weightedEdgeCount (G (r + 1)) (retainedGroup G leader t observer r H) Finset.univ := by
  classical
  unfold supply
  rw [selectedCounts_sum, weightedEdgeCount_transpose]
  have same : (supportAt G t observer (r + 1)).filter (fun a => history G leader (r + 1) a ∈
      children (levels t (history G leader t observer)) r H) = retainedGroup G leader t observer r H := by
    ext a
    simp only [Finset.mem_filter, children, retainedGroup]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1,
      selected_history_visible G leader t observer (r + 1) (by omega) a h.1, h.2⟩⟩
  rw [same]
  rfl
theorem selected_red (r : ℕ) (before : r < t) (H : FullHistory r) (b : V)
    (selected : b ∈ supportAt G t observer (r + 1)) :
    red r H (history G leader (r + 1) b) =
      weightedIncomingCount (G (r + 1)) (selectedGroup G leader t observer r H) b := by
  classical
  change (incoming (G (r + 1)) (history G leader r) b).count H = _
  rw [count_incoming]
  unfold weightedIncomingCount selectedGroup
  rw [Finset.sum_filter]
  calc
    _ = ∑ a ∈ supportAt G t observer r, if history G leader r a = H then G (r + 1) a b else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ outside
      rw [no_incoming_from_unselected G t observer r before a b outside selected]
      simp
    _ = _ := rfl
theorem selected_demand (r : ℕ) (before : r < t) (H : FullHistory r) :
    demand (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H =
      weightedEdgeCount (G (r + 1)) (selectedGroup G leader t observer r H)
        (supportAt G t observer (r + 1)) := by
  classical
  unfold demand
  rw [selectedCounts_sum]
  have same : (supportAt G t observer (r + 1)).filter (fun a => history G leader (r + 1) a ∈
      levels t (history G leader t observer) (r + 1)) = supportAt G t observer (r + 1) :=
    Finset.filter_eq_self.mpr (selected_history_visible G leader t observer (r + 1) (by omega))
  rw [same]
  exact Finset.sum_congr rfl (fun b hb => selected_red G leader t observer r before H b hb)
theorem selected_hidden (r : ℕ) (before : r < t) :
    hidden (Fintype.card V) (levels t (history G leader t observer)) (selectedCounts G leader t observer) r =
      Fintype.card V - (supportAt G t observer (r + 1)).card := by
  unfold hidden
  rw [selectedCounts_total G leader t observer (r + 1) (by omega)]
theorem selected_hidden_zero_iff (r : ℕ) (before : r < t) :
    hidden (Fintype.card V) (levels t (history G leader t observer)) (selectedCounts G leader t observer) r = 0 ↔
      supportAt G t observer (r + 1) = Finset.univ := by
  classical
  rw [selected_hidden G leader t observer r before, Nat.sub_eq_zero_iff_le]
  exact ⟨fun h => Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h),
    fun h => by simp [h]⟩
theorem selected_balance_full (r : ℕ) (before : r < t)
    (full : hidden (Fintype.card V) (levels t (history G leader t observer)) (selectedCounts G leader t observer) r = 0)
    (H : FullHistory r) :
    supply (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H =
      demand (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H := by
  classical
  have hn := (selected_hidden_zero_iff G leader t observer r before).mp full
  have ho : supportAt G t observer r = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    exact supportAt_nested G t observer r before (by rw [hn]; exact Finset.mem_univ _)
  rw [selected_supply G leader t observer r before H, selected_demand G leader t observer r before H]
  simp only [retainedGroup, selectedGroup, hn, ho]
theorem selected_balance_no_leaving (r : ℕ) (before : r < t) (H : FullHistory r)
    (none : leaving (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H = 0) :
    demand (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H ≤
      supply (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H := by
  rw [selected_supply G leader t observer r before H, selected_demand G leader t observer r before H,
    (no_leaving_iff_groups_eq G leader t observer r before H).mp none]
  exact weightedEdgeCount_mono_targets _ _ (Finset.subset_univ _)
theorem selected_supply_gt_demand (r : ℕ) (before : r < t) (H : FullHistory r)
    (none : leaving (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H = 0)
    (a b : V) (ha : a ∈ retainedGroup G leader t observer r H)
    (hb : b ∉ supportAt G t observer (r + 1)) (edge : 0 < G (r + 1) a b) :
    demand (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H <
      supply (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H := by
  have le := selected_balance_no_leaving G leader t observer r before H none
  apply lt_of_le_of_ne le
  intro eq
  have hn := (no_leaving_iff_groups_eq G leader t observer r before H).mp none
  rw [selected_supply G leader t observer r before H, selected_demand G leader t observer r before H, hn] at eq
  have zero := ShortAudit.no_arc_of_edge_count_eq (G (r + 1))
    (selectedGroup G leader t observer r H) (supportAt G t observer (r + 1)) eq.symm a (hn ▸ ha) b hb
  omega
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool) (t : ℕ) (observer : V)
abbrev ActualVertex (r : ℕ) := RoundVertex (Fintype.card V)
  (levels t (history G leader t observer)) (selectedCounts G leader t observer) r
abbrev actualArc (r : ℕ) := roundArc (Fintype.card V)
  (levels t (history G leader t observer)) (selectedCounts G leader t observer) r
theorem hidden_positive_of_outside (r : ℕ) (before : r < t) (a : V)
    (outside : a ∉ supportAt G t observer (r + 1)) :
    0 < hidden (Fintype.card V) (levels t (history G leader t observer))
      (selectedCounts G leader t observer) r := by
  apply Nat.pos_of_ne_zero
  intro zero
  have := (selected_hidden_zero_iff G leader t observer r before).mp zero
  exact outside (by rw [this]; exact Finset.mem_univ _)
noncomputable def projectAgent (r : ℕ) (before : r < t) (a : V) : ActualVertex G leader t observer r := by
  classical
  exact if ha : a ∈ supportAt G t observer (r + 1) then
    .inl ⟨history G leader (r + 1) a, selected_history_visible G leader t observer (r + 1) (by omega) a ha⟩
  else .inr (.inr ⟨0, by
    unfold outsideSize
    rw [if_pos (hidden_positive_of_outside G leader t observer r before a ha)]
    omega⟩)
theorem project_selected (r : ℕ) (before : r < t) (a : V)
    (ha : a ∈ supportAt G t observer (r + 1)) :
    projectAgent G leader t observer r before a =
      .inl ⟨history G leader (r + 1) a, selected_history_visible G leader t observer (r + 1) (by omega) a ha⟩ := by
  simp only [projectAgent, dif_pos ha]
theorem project_outside (r : ℕ) (before : r < t) (a : V)
    (ha : a ∉ supportAt G t observer (r + 1))
    (j : Fin (outsideSize (Fintype.card V) (levels t (history G leader t observer))
      (selectedCounts G leader t observer) r)) :
    projectAgent G leader t observer r before a = .inr (.inr j) := by
  simp only [projectAgent, dif_neg ha]
  congr 2
  apply Fin.ext
  change 0 = j.val
  have hj := j.isLt
  simp only [outsideSize, if_pos (hidden_positive_of_outside G leader t observer r before a ha)] at hj
  omega
theorem leaving_positive_of_departure (r : ℕ) (before : r < t) (H : FullHistory r)
    (a : V) (old : a ∈ selectedGroup G leader t observer r H)
    (outside : a ∉ supportAt G t observer (r + 1)) :
    0 < leaving (levels t (history G leader t observer)) (selectedCounts G leader t observer) r H := by
  classical
  rw [leaving_eq_difference_card G leader t observer r before H]
  exact Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ⟨old,
    fun h => outside (Finset.mem_filter.mp h).1⟩⟩
theorem degree_positive_of_edge (r : ℕ) (a b : V) (edge : 0 < G (r + 1) a b) :
    0 < degree r (history G leader (r + 1) a) := by
  exact lt_of_lt_of_le edge (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
theorem red_positive_of_edge (r : ℕ) (before : r < t) (a b : V)
    (selected : b ∈ supportAt G t observer (r + 1)) (edge : 0 < G (r + 1) a b) :
    0 < red r (history G leader r a) (history G leader (r + 1) b) := by
  classical
  have old : a ∈ supportAt G t observer r := by
    by_contra h
    have := no_incoming_from_unselected G t observer r before a b h selected
    omega
  rw [selected_red G leader t observer r before _ b selected]
  have member : a ∈ selectedGroup G leader t observer r (history G leader r a) :=
    Finset.mem_filter.mpr ⟨old, rfl⟩
  exact lt_of_lt_of_le edge (Finset.single_le_sum (f := fun x => G (r + 1) x b)
    (fun _ _ => Nat.zero_le _) member)
theorem project_edge (r : ℕ) (before : r < t) (a b : V) (edge : 0 < G (r + 1) a b) :
    Relation.ReflTransGen (actualArc G leader t observer r)
      (projectAgent G leader t observer r before a) (projectAgent G leader t observer r before b) := by
  classical
  by_cases ha : a ∈ supportAt G t observer (r + 1)
  · have au := selected_history_visible G leader t observer r (by omega) a
      (supportAt_nested G t observer r before ha)
    let u : VisibleNode (levels t (history G leader t observer)) r := ⟨history G leader r a, au⟩
    have first : actualArc G leader t observer r (projectAgent G leader t observer r before a) (.inr (.inl u)) := by
      rw [project_selected G leader t observer r before a ha]
      exact ⟨rfl, degree_positive_of_edge G leader r a b edge⟩
    apply (Relation.ReflTransGen.single first).trans
    apply Relation.ReflTransGen.single
    by_cases hb : b ∈ supportAt G t observer (r + 1)
    · rw [project_selected G leader t observer r before b hb]
      exact red_positive_of_edge G leader t observer r before a b hb edge
    · simp only [projectAgent, dif_neg hb]
      change 0 < leaving _ _ _ _ ∨ demand _ _ _ _ < supply _ _ _ _
      by_cases depart : 0 < leaving (levels t (history G leader t observer)) (selectedCounts G leader t observer) r u.val
      · exact Or.inl depart
      · exact Or.inr (selected_supply_gt_demand G leader t observer r before u.val (by omega) a b
          (Finset.mem_filter.mpr ⟨ha, rfl⟩) hb edge)
  · by_cases hb : b ∈ supportAt G t observer (r + 1)
    · have old : a ∈ supportAt G t observer r := by
        by_contra h
        have := no_incoming_from_unselected G t observer r before a b h hb
        omega
      let u : VisibleNode (levels t (history G leader t observer)) r :=
        ⟨history G leader r a, selected_history_visible G leader t observer r (by omega) a old⟩
      have first : actualArc G leader t observer r (projectAgent G leader t observer r before a) (.inr (.inl u)) := by
        simp only [projectAgent, dif_neg ha]
        exact leaving_positive_of_departure G leader t observer r before u.val a
          (Finset.mem_filter.mpr ⟨old, rfl⟩) ha
      apply (Relation.ReflTransGen.single first).trans
      apply Relation.ReflTransGen.single
      rw [project_selected G leader t observer r before b hb]
      exact red_positive_of_edge G leader t observer r before a b hb edge
    · have same : projectAgent G leader t observer r before a = projectAgent G leader t observer r before b := by
        simp only [projectAgent, dif_neg ha, dif_neg hb]
      rw [same]
theorem project_reachable (r : ℕ) (before : r < t) (a b : V)
    (path : Relation.ReflTransGen (fun a b => 0 < G (r + 1) a b) a b) :
    Relation.ReflTransGen (actualArc G leader t observer r)
      (projectAgent G leader t observer r before a) (projectAgent G leader t observer r before b) := by
  induction path with
  | refl => exact .refl
  | @tail b c p edge ih => exact ih.trans (project_edge G leader t observer r before b c edge)
theorem exists_positive_outgoing (r : ℕ)
    (connected : StronglyConnected (fun a b => 0 < G (r + 1) a b))
    (many : 1 < Fintype.card V) (a : V) : ∃ b, 0 < G (r + 1) a b := by
  classical
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card many a
  obtain ⟨x, y, hx, _, edge⟩ := exists_edge_leaving connected
    (Q := {a}) ⟨a, rfl⟩ ⟨b, hb⟩
  exact ⟨y, hx ▸ edge⟩
theorem auxiliary_access (r : ℕ) (before : r < t)
    (connected : StronglyConnected (fun a b => 0 < G (r + 1) a b))
    (many : 1 < Fintype.card V) (u : VisibleNode (levels t (history G leader t observer)) r) :
    ∃ a b, actualArc G leader t observer r (projectAgent G leader t observer r before a) (.inr (.inl u)) ∧
      actualArc G leader t observer r (.inr (.inl u)) (projectAgent G leader t observer r before b) := by
  classical
  have positive := (selectedCounts_positive_iff G leader t observer r (by omega) u.val).mpr u.property
  obtain ⟨a, ha⟩ := Finset.card_pos.mp positive
  obtain ⟨old, historyEq⟩ := Finset.mem_filter.mp ha
  by_cases selected : a ∈ supportAt G t observer (r + 1)
  · obtain ⟨b, edge⟩ := exists_positive_outgoing G r connected many a
    refine ⟨a, b, ?_, ?_⟩
    · rw [project_selected G leader t observer r before a selected]
      exact ⟨historyEq, degree_positive_of_edge G leader r a b edge⟩
    · by_cases hb : b ∈ supportAt G t observer (r + 1)
      · rw [project_selected G leader t observer r before b hb]
        change 0 < red r u.val (history G leader (r + 1) b)
        rw [← historyEq]
        exact red_positive_of_edge G leader t observer r before a b hb edge
      · simp only [projectAgent, dif_neg hb]
        change 0 < leaving _ _ _ _ ∨ demand _ _ _ _ < supply _ _ _ _
        by_cases depart : 0 < leaving (levels t (history G leader t observer)) (selectedCounts G leader t observer) r u.val
        · exact Or.inl depart
        · exact Or.inr (selected_supply_gt_demand G leader t observer r before u.val (by omega) a b
            (Finset.mem_filter.mpr ⟨selected, historyEq⟩) hb edge)
  · have depart := leaving_positive_of_departure G leader t observer r before u.val a ha selected
    refine ⟨a, a, ?_, ?_⟩
    · simp only [projectAgent, dif_neg selected]
      exact depart
    · simp only [projectAgent, dif_neg selected]
      exact Or.inl depart
theorem vertex_access (r : ℕ) (before : r < t)
    (connected : StronglyConnected (fun a b => 0 < G (r + 1) a b))
    (many : 1 < Fintype.card V) (x : ActualVertex G leader t observer r) :
    ∃ a b, Relation.ReflTransGen (actualArc G leader t observer r) x (projectAgent G leader t observer r before a) ∧
      Relation.ReflTransGen (actualArc G leader t observer r) (projectAgent G leader t observer r before b) x := by
  classical
  rcases x with v | u | j
  · have positive := (selectedCounts_positive_iff G leader t observer (r + 1) (by omega) v.val).mpr v.property
    obtain ⟨a, ha⟩ := Finset.card_pos.mp positive
    obtain ⟨selected, same⟩ := Finset.mem_filter.mp ha
    have heq : projectAgent G leader t observer r before a = .inl v := by
      rw [project_selected G leader t observer r before a selected]
      congr 1
      exact Subtype.ext same
    exact ⟨a, a, heq ▸ .refl, heq ▸ .refl⟩
  · obtain ⟨a, b, enter, leave⟩ := auxiliary_access G leader t observer r before connected many u
    exact ⟨b, a, .single leave, .single enter⟩
  · have positive : 0 < hidden (Fintype.card V) (levels t (history G leader t observer))
        (selectedCounts G leader t observer) r := by
      have hj := j.isLt
      by_contra hn
      simp [outsideSize, hn] at hj
    have outside : ∃ a, a ∉ supportAt G t observer (r + 1) := by
      by_contra hn
      push Not at hn
      have zero := (selected_hidden_zero_iff G leader t observer r before).mpr (Finset.eq_univ_of_forall hn)
      omega
    obtain ⟨a, ha⟩ := outside
    have heq := project_outside G leader t observer r before a ha j
    exact ⟨a, a, heq ▸ .refl, heq ▸ .refl⟩
theorem selected_connected (r : ℕ) (before : r < t)
    (connected : StronglyConnected (fun a b => 0 < G (r + 1) a b))
    (many : 1 < Fintype.card V) : StronglyConnected (actualArc G leader t observer r) := by
  intro x y
  obtain ⟨a, _, first, _⟩ := vertex_access G leader t observer r before connected many x
  obtain ⟨_, b, _, last⟩ := vertex_access G leader t observer r before connected many y
  exact first.trans ((project_reachable G leader t observer r before a b (connected a b)).trans last)
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
theorem certificate_of_actual {ell : ℕ} (valid : Admissible ell G leader)
    (t : ℕ) (observer : V) :
    Certificate ell (Fintype.card V) t (history G leader t observer)
      (selectedCounts G leader t observer) where
  leaders_positive := valid.positive
  order_ge_leaders := valid.leaderCount_le_card
  positive := fun r hr H visible => (selectedCounts_positive_iff G leader t observer r hr H).mpr visible
  bottom_one := selectedCounts_bottom G leader t observer
  initial_leaders := by
    have bound := initialCount_bound G leader t observer true
    exact bound.trans_eq valid.leaders
  initial_nonleaders := by
    have bound := initialCount_bound G leader t observer false
    have sum := nonleader_card_add_leader_card leader
    rw [valid.leaders] at sum
    omega
  parent_visible := fun r hr H hv => actual_parent_visible G leader t observer r hr H hv
  refinement := fun r hr H _ => selectedCounts_refinement G leader t observer r hr H
  balance_full := fun r hr hz H _ => selected_balance_full G leader t observer r hr hz H
  balance_no_leaving := fun r hr _ H _ hz => selected_balance_no_leaving G leader t observer r hr H hz
  connected := fun r hr many => selected_connected G leader t observer r hr (valid.connected (r + 1) (by omega)) many
theorem exists_certificate_of_actual {ell : ℕ} (valid : Admissible ell G leader)
    (t : ℕ) (observer : V) :
    ∃ k, Certificate ell (Fintype.card V) t (history G leader t observer) k :=
  ⟨selectedCounts G leader t observer, certificate_of_actual G leader valid t observer⟩
end Counting.Realizability
end


