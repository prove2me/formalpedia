-- Prove2me | solution 1 for DynApproxIdx.Main.weighted_errata_payload_sizes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:36:22.871896+00:00
-- url     : https://prove2.me/submissions/4f4860af-a26d-483b-a857-6273c296e2f5

import Definitions.hex_02.hex_07.Def_DynApproxIdx_Main_WeightedPayloadTrace
import Theorems.hex_d2.hex_48.Thm_DynApproxIdx_Main_weighted_errata_rank_trace
import Theorems.hex_2a.hex_45.Thm_DynApproxIdx_Main_ordered_errata_group_routing
open DynApproxIdx.Main ErrataBuckets ErrataRankTrace BatchedErrata StaticCatalogs WeightedPayloadTrace GroupRouting WeightedGroups
private theorem gather_ok (tag : Entry → ℕ) (xs : List Entry)
    (ord : xs.Pairwise fun x y => tag x ≤ tag y) :
    let bs := gather tag xs
    bs.flatMap Prod.snd=xs ∧ (bs.Pairwise fun x y => x.1 < y.1) ∧
    ∀ b∈bs, b.2≠[] ∧ ∀ x∈b.2, tag x=b.1 := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    obtain ⟨lx,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨e,sorted,elem⟩ := ih tail
    cases bq : gather tag xs with
    | nil =>
      simp only [bq,List.flatMap_nil] at e
      simp [gather,←e];grind
    | cons b bs =>
      rw [bq] at e sorted elem
      obtain ⟨later,bs_ord⟩ := List.pairwise_cons.mp sorted
      obtain ⟨ne,same⟩ := elem b (.head _)
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
      have lower : tag x ≤ b.1 := by
        rw [←same y hy]
        apply lx
        rw [←e]
        exact List.mem_flatMap.mpr ⟨b,.head _,hy⟩
      rcases b with ⟨j,es⟩
      by_cases h : tag x=j
      · simp only [gather,bq,h,if_true,List.flatMap_cons] at ⊢ e
        refine ⟨by rw [←e];rfl,List.pairwise_cons.mpr ⟨later,bs_ord⟩,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl|inbs
        · exact ⟨by simp,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ h) (same y)⟩
        · exact elem z (.tail _ inbs)
      · simp only [gather,bq,h,if_false]
        refine ⟨by simpa using congrArg (List.cons x) e,?_,?_⟩
        · refine List.pairwise_cons.mpr ⟨?_,sorted⟩
          intro z hz
          have lt : tag x < j := lt_of_le_of_ne lower h
          rcases List.mem_cons.mp hz with rfl|hb
          · exact lt
          · exact lt.trans (later _ hb)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hb
          · simp
          · exact elem z hb

private theorem bins_ok (tag : Entry → ℕ) (xs : List Entry) :
    let bs := bins tag xs
    (bs.flatMap Prod.snd).Perm xs ∧ (bs.Pairwise fun x y => x.1 < y.1) ∧
    ∀ b∈bs, b.2≠[] ∧ ∀ x∈b.2, tag x=b.1 := by
  let le (a b : Entry) := decide (tag a ≤ tag b)
  have so := List.pairwise_mergeSort (le:=le) (by intro a b c;simpa only [le,decide_eq_true_eq] using (le_trans : tag a ≤ tag b → tag b ≤ tag c → tag a ≤ tag c))
        (by intro a b;simpa [le] using le_total (tag a) (tag b)) xs
  have ⟨e,ord,mem⟩ := gather_ok tag (xs.mergeSort le) (by simpa only [le,decide_eq_true_eq] using so)
  exact ⟨e ▸ List.mergeSort_perm xs le,ord,mem⟩

private theorem lookup_exact (bs : List Bucket) (ord : bs.Pairwise fun x y => x.1 < y.1) :
    ∀ b∈bs, contentsOf bs b.1=b.2 := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h
    · simp [contentsOf,List.lookup]
    · have ne := (head b h).ne
      have no : (b.1 == a.1)=false := beq_eq_false_iff_ne.mpr (Ne.symm ne)
      simpa only [contentsOf,List.lookup,no] using ih tail b h


theorem solution (xs : List Entry) (tag : Entry → ℕ) (q : ℕ) :
    let bs := bins tag xs
    let h := splitAt bs q
    let pk := packets bs q
    pk.flatten.Perm (payloads bs h.lower ++ payloads bs h.upper) ∧
    pk.length = h.steps ∧
    (∀ i (hi : i<pk.length), pk[i].length≤2 ∧
      ∀ db∈pk[i], db.length*2^i ≤ xs.length) ∧
    (∀ a∈h.equal.toList, (contentsOf bs a.1).length * 2^(pk.length-1) ≤ xs.length) ∧
    (xs≠[] → 2^(pk.length-1) ≤ xs.length) := by
  let bs := bins tag xs
  let h := splitAt bs q
  let tr := hierarchy bs
  let pk := packets bs q
  obtain ⟨perm,ord,labels⟩ := bins_ok tag xs
  have pos (i : Item) (hi : i∈weights bs) : 0 < i.2 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff.mpr (labels b hb).1
  have sord : (weights bs).Pairwise fun i j => i.1 < j.1 := List.pairwise_map.mpr ord
  have mass_eq : mass (weights bs)=xs.length := by
    rw [←perm.length_eq,List.length_flatMap]
    simp [weights,mass,List.map_map,Function.comp_def,bs]
  obtain ⟨parts,_,_,_,_,equalB,global⟩ := ordered_errata_group_routing (weights bs) pos sord q
  change h.lower.flatMap members ++ h.equal.toList ++ h.upper.flatMap members=weights bs at parts
  have label (a : Item) (ha : a∈weights bs) : (contentsOf bs a.1).length = a.2 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [lookup_exact bs ord b hb]
  have submem (p : Piece) (hp : p∈h.lower++h.upper) (a : Item) (ha : a∈members p) : a∈weights bs := by
    rw [←parts]
    rcases List.mem_append.mp hp with l|u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,l,ha⟩))
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,u,ha⟩)
  obtain ⟨pm,pl,vl,itemB,visitB,_⟩ := weighted_errata_rank_trace (weights bs) pos q
  change (emitted q tr).flatten.Perm (h.lower++h.upper) at pm
  change (emitted q tr).length = h.steps at pl
  change (visited q tr).length = h.steps at vl
  have eqLen : pk.length=h.steps := by change ((emitted q tr).map _).length = _; rwa [List.length_map]
  refine ⟨?_,eqLen,?_,?_,?_⟩
  · have eq := pm.map (fun p => grouped bs (members p))
    change ((emitted q tr).map (fun row => row.map (fun p => grouped bs (members p)))).flatten.Perm _
    simp only [List.map_flatten,List.map_append] at eq
    exact eq
  · intro i hi
    have memi : i<(emitted q tr).length := by simpa [pk,packets,tr] using hi
    have vi : i<(visited q tr).length := by simpa only [vl,←pl] using memi
    have ⟨small,pg⟩ := itemB i memi
    change (packets bs q)[i].length≤2 ∧ _
    simp only [packets,List.getElem_map,payloads,List.length_map] at *
    refine ⟨small,?_⟩
    intro db dmem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp dmem
    have hp' : p∈h.lower++h.upper := pm.mem_iff.mp (List.mem_flatten.mpr ⟨_,List.getElem_mem memi,hp⟩)
    have length_eq : (grouped bs (members p)).length=mass (members p) := by
      rw [grouped,List.length_flatMap,mass]
      exact congrArg List.sum (List.map_congr_left (fun a ha => label a (submem p hp' a ha)))
    rw [length_eq,←mass_eq]
    have a := pg p hp
    change mass (members p) ≤ (visited q tr)[i]?.getD 0 at a
    rw [List.getElem?_eq_getElem vi] at a
    exact (Nat.mul_le_mul_right _ a).trans (visitB i vi)
  · intro a ha
    have aw : a∈weights bs := by rw [←parts];exact List.mem_append_left _ (List.mem_append_right _ ha)
    rw [label a aw,eqLen,←mass_eq]
    have bound := equalB a ha
    change a.2*2^h.steps ≤ 2*mass (weights bs) at bound
    have small : a.2 ≤ mass (weights bs) := by
      unfold mass
      exact List.le_sum_of_mem (List.mem_map_of_mem (f:=Prod.snd) aw)
    cases he : h.steps with
    | zero => simpa using small
    | succ n => rw [he,pow_succ,←Nat.mul_assoc] at bound; simp;omega
  · intro nonempty
    have posx := List.length_pos_iff.mpr nonempty
    rw [eqLen]
    change 2^h.steps ≤ max 1 (2*mass (weights bs)) at global
    rw [mass_eq,max_eq_right (by omega)] at global
    cases he : h.steps with
    | zero => simp;omega
    | succ n => rw [he,pow_succ] at global;simp;omega
