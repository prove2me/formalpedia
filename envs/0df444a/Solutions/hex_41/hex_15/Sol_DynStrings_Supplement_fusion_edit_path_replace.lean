-- Prove2me | solution 1 for DynStrings.Supplement.fusion_edit_path_replace
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T13:17:01.693367+00:00
-- url     : https://prove2.me/submissions/680f3035-092f-41e3-9fab-8740055fc7f7

import Definitions.hex_63.hex_75.Def_DynStrings_Supplement_FusionEditPath

namespace DynStrings.Supplement.FusionTrie

private theorem filter_length_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    (keys.filter fun x => decide (x < keys[i])).length = i := by
  induction keys generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    cases i with
    | zero =>
      have hnone : (tail.filter fun x => decide (x < head)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simpa using (Nat.not_lt_of_le (hhead a ha).le)
      simp [hnone]
    | succ i =>
      have hi' : i < tail.length := by simpa using hi
      have hfirst := hhead tail[i] (List.getElem_mem hi')
      have he := ih htail i hi'
      simp [List.getElem_cons_succ, hfirst, he]

/-- A row in strict order has its physical row number as strict rank. -/
theorem strict_rank_at_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    keyRank keys.toFinset keys[i] = i := by
  unfold keyRank
  have hnd : keys.Nodup := h.imp (fun hab => Nat.ne_of_lt hab)
  let p := fun (a : ℕ) => decide (a < keys[i])
  have he : (keys.filter p).toFinset = keys.toFinset.filter (· < keys[i]) := by
    ext a
    simp [p]
  rw [← he, List.toFinset_card_of_nodup (hnd.filter p)]
  exact filter_length_row keys h i hi

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem rank_mono (keys : Finset ℕ) {x y : ℕ} (h : x ≤ y) : keyRank keys x ≤ keyRank keys y := by
  apply Finset.card_le_card
  intro k hk
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans_le h⟩

theorem rank_fence_iff (keys : List ℕ) (hs : keys.Pairwise (· < ·)) (x j : ℕ) (hj : j < keys.length) :
    j < keyRank keys.toFinset x ↔ keys[j] < x := by
  have hRank := strict_rank_at_row keys hs j hj
  constructor
  · intro hlt
    by_contra! hGe
    exact (Nat.not_lt_of_ge (hRank ▸ rank_mono keys.toFinset hGe)) hlt
  · intro hlt
    rw [← hRank]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro k hk
      obtain ⟨hk, hlt'⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk, hlt'.trans hlt⟩
    · intro he
      have hm : keys[j] ∈ keys.toFinset.filter (· < x) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hj), hlt⟩
      rw [← he] at hm
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hm).2

theorem rank_below_fence {keys : List ℕ} (hs : keys.Pairwise (· < ·)) {x upper : ℕ}
    (hu : upper ∈ keys) (hx : x ≤ upper) : keyRank keys.toFinset x < keys.length := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hu
  apply LT.lt.trans_le' hj
  rw [← strict_rank_at_row keys hs j hj]
  exact rank_mono _ (he ▸ hx)

theorem rank_fence_contains {keys : List ℕ} (hs : keys.Pairwise (· < ·)) {x : ℕ}
    (hi : keyRank keys.toFinset x < keys.length) : x ≤ keys[keyRank keys.toFinset x] :=
  Nat.le_of_not_gt (fun h => Nat.lt_irrefl _ ((rank_fence_iff keys hs x _ hi).mpr h))

theorem FusionTreeDescriptor.copyAt {w : ℕ} {m n : Mem w} {entry addr dataAddr : ℕ} {tag : Bool}
    (h : FusionTreeDescriptor m entry addr dataAddr tag) (he : n.heap entry = m.heap entry) :
    FusionTreeDescriptor n entry addr dataAddr tag := by
  refine ⟨?_⟩
  rw [he]
  exact h.cells

def FusionSearchNode.copyAt {w : ℕ} {m n : Mem w} {addr dataAddr : ℕ} {keys : List ℕ} {values : List (Val w)}
    (h : FusionSearchNode m addr dataAddr keys values) (hhead : n.heap addr = m.heap addr)
    (hkeys : n.heap h.keyAddr = m.heap h.keyAddr) (hdata : n.heap dataAddr = m.heap dataAddr) :
    FusionSearchNode n addr dataAddr keys values where
  layout := h.layout
  head := h.head
  slots := h.slots
  keyAddr := h.keyAddr
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  valid := h.valid
  node := by
    refine ⟨hhead.trans h.node.header, h.node.headerSize, h.node.firstWords, h.node.secondWords,
      h.node.matchingWords, h.node.mask, h.node.pointer, h.node.slotWord, h.node.slotWidth, ?_⟩
    refine ⟨?_, h.node.keyBlock.distinct, h.node.keyBlock.wordFit⟩
    rw [hkeys]
    exact h.node.keyBlock.contents
  payloadBlock := by
    refine ⟨?_⟩
    rw [hdata]
    exact h.payloadBlock.contents
  sorted := h.sorted
  covers := h.covers
  columnsFit := h.columnsFit
  rowWidthFit := h.rowWidthFit
  rowsFit := h.rowsFit
  slotWidthPositive := h.slotWidthPositive
  slotsFit := h.slotsFit
  slotBound := h.slotBound

private theorem routed_entry_index {w : ℕ} (fences : List ℕ) (children : List (ℕ × List (ℕ × Val w)))
    (hs : fences.Pairwise (· < ·)) (aligned : children.length = fences.length)
    (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
      item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
    {x j : ℕ} (hit : keyRank fences.toFinset x < children.length) (hj : j < children.length)
    {value : Val w} (h : (x, value) ∈ children[j].2) :
    j = keyRank fences.toFinset x := by
  obtain ⟨hUp, hLow⟩ := ranges j hj (x, value) h
  have hA : ¬j < keyRank fences.toFinset x := fun hjlt =>
    Nat.not_lt_of_ge hUp ((rank_fence_iff fences hs x j (aligned ▸ hj)).mp hjlt)
  have hB : ¬keyRank fences.toFinset x < j := fun hjgt =>
    Nat.not_lt_of_ge (rank_fence_contains hs (aligned ▸ hit)) (hLow _ hjgt)
  omega

private theorem set_child_fst {α β : Type*} (xs : List (α × β)) (i : ℕ) (hi : i < xs.length) (value : β) :
    (xs.set i (xs[i].1, value)).map Prod.fst = xs.map Prod.fst := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    by_cases he : j = i
    · subst j
      simp
    · simp [List.getElem_set_ne, he, Ne.symm he]

private theorem edit_preserves_entries {w : ℕ} (fences : List ℕ)
    (children : List (ℕ × List (ℕ × Val w))) (next : List (ℕ × Val w))
    (hs : fences.Pairwise (· < ·)) (aligned : children.length = fences.length)
    (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
      item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
    (x : ℕ) (replacement : Val w → Prop)
    (hit : keyRank fences.toFinset x < children.length)
    (hEdit : ∀ item, item ∈ next ↔
      if item.1 = x then replacement item.2 else item ∈ children[keyRank fences.toFinset x].2) :
    let i := keyRank fences.toFinset x
    let changed := children.set i (children[i].1, next)
    ∀ item, item ∈ changed.flatMap Prod.snd ↔
      if item.1 = x then replacement item.2 else item ∈ children.flatMap Prod.snd := by
  intro i changed item
  have hLen : changed.length = children.length := by simp [changed]
  have atHit : ∀ (hi : i < changed.length), changed[i].2 = next := by
    intro hi
    simp [changed, hit]
  have atOther (j : ℕ) (hj : j < changed.length) (hne : j ≠ i) :
      changed[j].2 = (children[j]'(hLen ▸ hj)).2 := by
    simp [changed, List.getElem_set_ne, hne, Ne.symm hne]
  by_cases he : item.1 = x
  · simp only [if_pos he]
    constructor
    · intro hm
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hj' : j = i
      · subst j
        rw [atHit] at hm
        simpa only [if_pos he] using (hEdit item).mp hm
      · rw [atOther j hj hj'] at hm
        have hPair : item = (x, item.2) := by cases item; simp_all
        have hEq := routed_entry_index fences children hs aligned ranges hit (hLen ▸ hj) (hPair ▸ hm)
        exact (hj' hEq).elim
    · intro hv
      have hm : item ∈ next := (hEdit item).mpr (by simpa only [if_pos he] using hv)
      have hi : i < changed.length := by simpa only [hLen] using hit
      exact List.mem_flatMap.mpr ⟨changed[i], List.getElem_mem hi, (atHit hi).symm ▸ hm⟩
  · simp only [if_neg he]
    constructor
    · intro hm
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hj' : j = i
      · subst j
        rw [atHit] at hm
        exact List.mem_flatMap.mpr ⟨children[i], List.getElem_mem hit, by
          simpa only [if_neg he] using (hEdit item).mp hm⟩
      · exact List.mem_flatMap.mpr ⟨children[j]'(hLen ▸ hj), List.getElem_mem (hLen ▸ hj),
          atOther j hj hj' ▸ hm⟩
    · intro hm
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hj' : j < changed.length := by simpa only [hLen] using hj
      refine List.mem_flatMap.mpr ⟨changed[j], List.getElem_mem hj', ?_⟩
      by_cases hj0 : j = i
      · subst j
        rw [atHit]
        exact (hEdit item).mpr (by simpa only [if_neg he] using hm)
      · exact (atOther j hj' hj0).symm ▸ hm

/-- Replace the reached leaf and rebuild the logical certificates on its
ancestors. The program need not write those ancestors when no split or
merge is required. The nonempty premise is only required below the root. -/
theorem FusionEditPath.replace {w : ℕ} {m n : Mem w} {b x : ℕ} {writes : Finset ℕ}
    {target bound entry height upper : ℕ} {leafRows rows newLeaf : List (ℕ × Val w)}
    (path : FusionEditPath m b x writes target bound leafRows entry height upper rows)
    (frame : FusionHeapFrame writes m n)
    (replacement : Val w → Prop)
    (updated : FusionTreeRep n b target 0 bound newLeaf)
    (hNonempty : 0 < height → 0 < newLeaf.length)
    (hEdit : ∀ item, item ∈ newLeaf ↔ if item.1 = x then replacement item.2 else item ∈ leafRows) :
    ∃ newRows, FusionTreeRep n b entry height upper newRows ∧
      (0 < newLeaf.length → 0 < newRows.length) ∧
      ∀ item, item ∈ newRows ↔ if item.1 = x then replacement item.2 else item ∈ rows := by
  induction path with
  | leaf old fits => exact ⟨newLeaf, updated, id, hEdit⟩
  | @branch entry addr dataAddr upper height fences children desc node lastFence aligned enough nonempty ranges
      hEntry hHead hKeyAddr hData hit siblings child ih =>
    let i := keyRank fences.toFinset x
    obtain ⟨next, hNext, hNextNonempty, hChildEdit⟩ := ih (fun _ => hNonempty (Nat.succ_pos _))
    let changed := children.set i (children[i].1, next)
    have hLen : changed.length = children.length := by simp [changed]
    have hi : i < fences.length := aligned ▸ hit
    have hLeafNonempty := hNonempty (Nat.succ_pos _)
    have hNewNonempty := hNextNonempty hLeafNonempty
    have changedHit : ∀ (hi : i < changed.length), changed[i] = (children[i].1, next) := by
      intro hi
      simp [changed, hit]
    have changedOther (j : ℕ) (hj : j < changed.length) (hne : j ≠ i) :
        changed[j] = children[j]'(hLen ▸ hj) := by
      simp [changed, List.getElem_set_ne, hne, Ne.symm hne]
    have newNode : FusionSearchNode n addr dataAddr fences (changed.map fun c => .ptr c.1) := by
      have he : (changed.map fun c => Val.ptr (w := w) c.1) = children.map fun c => Val.ptr (w := w) c.1 := by
        simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map (Val.ptr (w := w))) (set_child_fst children i hit next)
      rw [he]
      exact node.copyAt (frame _ hHead) (frame _ hKeyAddr) (frame _ hData)
    refine ⟨changed.flatMap Prod.snd,
      .branch (desc.copyAt (frame _ hEntry)) newNode lastFence (hLen.trans aligned)
        (hLen.symm ▸ enough) ?_ ?_ ?_, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst j
        rw [changedHit]
        exact hNewNonempty
      · rw [changedOther j hj hji]
        exact nonempty j (hLen ▸ hj)
    · intro j hj item hm
      by_cases hji : j = i
      · subst j
        rw [changedHit] at hm
        by_cases he : item.1 = x
        · rw [he]
          exact ⟨rank_fence_contains node.sorted hi, fun l hl =>
            (rank_fence_iff fences node.sorted x l (hl.trans hi)).mp hl⟩
        · exact ranges i hit item (by simpa only [if_neg he] using (hChildEdit item).mp hm)
      · rw [changedOther j hj hji] at hm
        exact ranges j (hLen ▸ hj) item hm
    · intro j hj
      by_cases hji : j = i
      · subst j
        simpa only [changedHit] using hNext
      · rw [changedOther j hj hji]
        obtain ⟨footprint, hDisjoint, hStable⟩ := siblings j (hLen ▸ hj) hji
        exact hStable n (fun a ha => frame a (Finset.disjoint_left.mp hDisjoint ha))
    · intro _
      have hi' : i < changed.length := hLen.symm ▸ hit
      obtain ⟨item, hm⟩ := List.exists_mem_of_ne_nil next (List.ne_nil_of_length_pos hNewNonempty)
      have hMem : item ∈ changed.flatMap Prod.snd :=
        List.mem_flatMap.mpr ⟨changed[i], List.getElem_mem hi', by simpa only [changedHit] using hm⟩
      exact List.length_pos_of_mem hMem
    · exact edit_preserves_entries fences children next node.sorted aligned ranges x replacement hit hChildEdit

end DynStrings.Supplement.FusionFields

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem solution {w : ℕ} {m n : Mem w} {b x : ℕ} {writes : Finset ℕ}
    {target bound entry height upper : ℕ} {leafRows rows newLeaf : List (ℕ × Val w)}
    (path : FusionEditPath m b x writes target bound leafRows entry height upper rows)
    (frame : FusionHeapFrame writes m n)
    (replacement : Val w → Prop)
    (updated : FusionTreeRep n b target 0 bound newLeaf)
    (hNonempty : 0 < height → 0 < newLeaf.length)
    (hEdit : ∀ item, item ∈ newLeaf ↔ if item.1 = x then replacement item.2 else item ∈ leafRows) :
    ∃ newRows, FusionTreeRep n b entry height upper newRows ∧
      (0 < newLeaf.length → 0 < newRows.length) ∧
      ∀ item, item ∈ newRows ↔ if item.1 = x then replacement item.2 else item ∈ rows :=
  path.replace frame replacement updated hNonempty hEdit
