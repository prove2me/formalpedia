-- Prove2me | solution 1 for DynApproxIdx.Main.prepared_errata_light_child_halving
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:50:47.281589+00:00
-- url     : https://prove2.me/submissions/8b456ade-e7a3-47e1-938c-a7a049ab2c46

import Definitions.hex_58.hex_d7.Def_DynApproxIdx_Main_PreparedLightChildren
import Theorems.hex_2a.hex_45.Thm_DynApproxIdx_Main_ordered_errata_group_routing
import Theorems.hex_f3.hex_22.Thm_DynApproxIdx_Main_weighted_errata_group_cover
import Theorems.hex_61.hex_89.Thm_DynApproxIdx_Main_batched_errata_light_call_halving
open DynApproxIdx.Main WeightedGroups GroupRouting ErrataDivergence BatchedErrata ErrataBuckets StaticCatalogs StaticBucketStorage MajorityReference PreparedLightChildren SubstitutionCoordinates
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


private theorem bucket_info (xs : List Entry) (tag : Entry → ℕ) :
    let bs := bins tag xs
    contents (hierarchy bs)=weights bs ∧
    ∀ a∈contents (hierarchy bs), a∈(splitAt bs a.1).equal.toList ∧
      (∀ e∈contentsOf bs a.1,tag e=a.1 ∧ e∈xs) := by
  let bs := bins tag xs
  obtain ⟨perm,ord,labels⟩ := bins_ok tag xs
  have pos (i : Item) (hi : i∈weights bs) : 0 < i.2 := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff.mpr (labels b hb).1
  have same := (weighted_errata_group_cover (weights bs) pos).1
  refine ⟨same,?_⟩
  intro a ha
  change a∈contents (build _ (weights bs)) at ha
  rw [same] at ha
  have sorted : (weights bs).Pairwise fun a b => a.1<b.1 := List.pairwise_map.mpr ord
  have ⟨parts,lo,_,up,_⟩ := ordered_errata_group_routing (weights bs) pos sorted a.1
  constructor
  · have m := parts.symm ▸ ha
    rcases List.mem_append.mp m with t|t
    · rcases List.mem_append.mp t with t|e
      · exact False.elim (Nat.lt_irrefl _ (lo a t))
      · exact e
    · exact False.elim (Nat.lt_irrefl _ (up a t))
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    intro e he
    change e∈contentsOf bs b.1 at he
    rw [lookup_exact bs ord b hb] at he
    exact ⟨(labels b hb).2 e he,perm.mem_iff.mp (List.mem_flatMap.mpr ⟨b,hb,he⟩)⟩

private theorem witness (r : Word) (xs ys : List Entry) (mem : ys∈(family r xs).child) (non : ys≠[]) :
    ∃ p q, Call.same q ys∈batch r p xs := by
  let bs := depthCatalogs r xs
  obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp mem
  obtain ⟨sources,hsrc,mid⟩ := List.mem_flatMap.mp hraw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hsrc
  let sources := suffixes a.1 (contentsOf bs a.1)
  let sy := symbolBins sources
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mid
  let raw := contentsOf sy b.1
  change transform tails raw≠[] at non
  have ex : ∃ t∈raw,t.2≠[] := by
    by_contra neg
    apply non
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨t,ht,sm⟩ := List.mem_flatMap.mp he
    obtain ⟨z,hz,_⟩ := List.mem_map.mp sm
    have empty : t.2=[] := by by_contra h;exact neg ⟨t,ht,h⟩
    simp [tails,empty] at hz
  obtain ⟨t,ht,tn⟩ := ex
  have ⟨br,allb⟩ := (bucket_info sources (fun t => nextKey t.2)).2 b hb
  have ⟨tag,keymem⟩ := allb t ht
  change t∈suffixes a.1 (contentsOf bs a.1) at keymem
  obtain ⟨orig,om,ot⟩ := List.mem_map.mp keymem
  have ⟨ar,alla⟩ := (bucket_info xs (fun e => lcp r e.2)).2 a ha
  have ao := (alla orig om).1
  have same : orig.2.drop a.1=t.2 := congrArg Prod.snd ot
  cases ep : t.2 with
  | nil => exact False.elim (tn ep)
  | cons x q =>
    have next : b.1=x+1 := by simpa [ep,nextKey] using tag.symm
    refine ⟨orig.2,q,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,?_,?_⟩)⟩
    · change a∈(splitAt bs (lcp r orig.2)).equal.toList
      rw [ao];exact ar
    · change Call.same q _∈sameDepth (orig.2.drop (lcp r orig.2)) sources
      rw [ao,same,ep]
      apply List.mem_append_right;apply List.mem_map.mpr
      exact ⟨b,next ▸ br,rfl⟩

theorem solution (substitutions : Bool) (xs : List Entry) :
    let r := heavy (xs.map Prod.snd)
    ∀ ys∈(familyFor substitutions r xs).child,
      2*ys.length ≤ xs.length ∧ (ys≠[] → ∃ p q, Call.same q ys∈batch r p xs) := by
  intro r ys mem
  have he : ys∈(family r xs).child := by cases substitutions <;> exact mem
  by_cases z : ys=[]
  · simp [z]
  · have ⟨p,q,m⟩ := witness r xs ys he z
    exact ⟨(batched_errata_light_call_halving p xs q ys m).2.1,fun _ => ⟨p,q,m⟩⟩
