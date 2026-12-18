-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_bucket_route_partition
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:43:31.82894+00:00
-- url     : https://prove2.me/submissions/bbeab83f-4568-4a0a-bfdf-ae5e0ac38380

import Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

private theorem split_spec (xs : List Item) (q : ℕ) (h : q < mass xs) :
    ∃ a t b, split xs q = (a,some t,b) ∧ xs = a ++ [t] ++ b ∧
      mass a ≤ q ∧ mass b + q < mass xs := by
  induction xs generalizing q with
  | nil => simp [mass] at h
  | cons i xs ih =>
    have m : ∀ x : Item, ∀ ys : List Item, mass (x::ys) = x.2 + mass ys :=
      fun x ys => by simp [mass]
    rw [m] at h ⊢
    by_cases hi : q < i.2
    · exact ⟨[],i,xs, by simp [split,hi], rfl, Nat.zero_le _, by omega⟩
    · obtain ⟨a,t,b,e,r,ha,hb⟩ := ih (q-i.2) (by omega)
      exact ⟨i::a,t,b,by simp [split,hi,e],by rw [r];rfl,by rw [m];omega,by omega⟩

theorem build_exact (f : ℕ) (xs : List Item) (hp : ∀ x ∈ xs, 0 < x.2)
    (h : mass xs < 2^f) (q : ℕ) :
    contents (build f xs) = xs ∧ (route q (build f xs)).steps ≤ f := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons i xs =>
      have := hp i (by simp)
      simp [mass] at h
      omega
  | succ f ih =>
    by_cases he : xs = []
    · subst xs; simp [build,split,contents,route]
    have hm : 0 < mass xs := by
      cases xs with
      | nil => contradiction
      | cons i xs =>
        have := hp i (by simp)
        simp [mass]
        omega
    obtain ⟨a,t,b,e,r,ha,hb⟩ := split_spec xs (mass xs/2) (by omega)
    rw [Nat.pow_succ] at h
    obtain ⟨ea,sa⟩ := ih a (fun x hx => hp x (by rw [r];simp [hx])) (by omega)
    obtain ⟨eb,sb⟩ := ih b (fun x hx => hp x (by rw [r];simp [hx])) (by omega)
    simp only [build,e,contents,ea,eb]
    refine ⟨r.symm,?_⟩
    rw [route]
    split
    · exact Nat.succ_le_succ sa
    · split
      · exact Nat.succ_le_succ sb
      · exact Nat.succ_le_succ (Nat.zero_le _)

theorem pieces_bound (q : ℕ) (t : Tree) :
    (route q t).lower.length + (route q t).upper.length ≤ 2*(route q t).steps := by
  induction t with
  | empty => simp [route]
  | node a t b ih jh =>
    simp only [route]
    split
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · split
      · simp only [List.length_append,List.length_cons,List.length_nil]; omega
      · exact le_rfl
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting

def payload (ps : List Piece) := ps.flatMap members

theorem route_correct (q : ℕ) (tree : Tree)
    (hs : (contents tree).Pairwise (fun a b => a.1 < b.1)) :
    let g := route q tree
    payload g.lower ++ g.equal.toList ++ payload g.upper = contents tree ∧
    (∀ i ∈ payload g.lower, i.1 < q) ∧
    (∀ i ∈ g.equal.toList, i.1 = q) ∧
    (∀ i ∈ payload g.upper, q < i.1) := by
  induction tree with
  | empty => simp [route,payload,contents]
  | node a t b ih jh =>
    simp only [contents,List.append_assoc,List.singleton_append,List.pairwise_append,
      List.pairwise_cons] at hs
    have ha : ∀ i ∈ contents a, i.1 < t.1 := fun i hi => hs.2.2 i hi t (by simp)
    have hb := hs.2.1.1
    obtain ⟨ea,la,ma,ua⟩ := ih hs.1
    obtain ⟨eb,lb,mb,ub⟩ := jh hs.2.1.2
    simp only [route,contents]
    split
    next h =>
      refine ⟨?_,la,ma,?_⟩
      · simp [payload, members, List.append_assoc] at ea ⊢
        rw [← ea]; simp
      · intro i hi
        simp [payload,members] at hi
        rcases hi with hi|rfl|hi
        · exact ua i (by simpa [payload,members] using hi)
        · exact h
        · exact Nat.lt_trans h (hb i hi)
    next h =>
      split
      next j =>
        refine ⟨?_,?_,mb,ub⟩
        · simp [payload,members,List.append_assoc] at eb ⊢
          rw [← eb]
        · intro i hi
          simp [payload,members] at hi
          rcases hi with hi|rfl|hi
          · exact Nat.lt_trans (ha i hi) j
          · exact j
          · exact lb i (by simpa [payload,members] using hi)
      next j =>
        have eq := Nat.le_antisymm (Nat.le_of_not_gt h) (Nat.le_of_not_gt j)
        subst q
        simp [payload,members]
        exact ⟨fun x y => ha (x,y),fun x y => hb (x,y)⟩
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.ErrataBuckets
open WeightedGroups GroupRouting

def good (tag : Entry → ℕ) (bs : List Bucket) :=
  bs.Pairwise (fun a b => a.1 < b.1) ∧
  ∀ b ∈ bs, b.2 ≠ [] ∧ ∀ x ∈ b.2, tag x = b.1

theorem gather_spec (tag : Entry → ℕ) (xs : List Entry)
    (hs : xs.Pairwise (fun x y => tag x ≤ tag y)) :
    (gather tag xs).flatMap Prod.snd = xs ∧ good tag (gather tag xs) := by
  induction xs with
  | nil => simp [gather,good]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hs
    obtain ⟨e,hg⟩ := ih hxs
    rw [gather]
    cases hh : gather tag xs with
    | nil =>
      rw [hh] at e
      subst xs
      simp [good]
      exact fun _ _ h => congrArg tag h
    | cons b bs =>
      obtain ⟨j,ys⟩ := b
      rw [hh] at e hg
      obtain ⟨hp,hy⟩ := hg
      obtain ⟨ne,ty⟩ := hy (j,ys) (by simp)
      have le : tag x ≤ j := by
        cases ys with
        | nil => contradiction
        | cons y ys =>
          have := hx y (by rw [← e];simp)
          exact this.trans_eq (ty y (by simp))
      obtain ⟨hj,ht⟩ := List.pairwise_cons.mp hp
      by_cases eq : tag x = j
      · simp only [if_pos eq]
        refine ⟨by rw [← e];simp, List.pairwise_cons.mpr ⟨hj,ht⟩,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · refine ⟨by simp,?_⟩
          intro y h
          rcases List.mem_cons.mp h with rfl|h
          · exact eq
          · exact ty _ h
        · exact hy b (by simp [hb])
      · simp only [if_neg eq]
        refine ⟨by rw [← e];simp,List.pairwise_cons.mpr ⟨?_,hp⟩,?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · exact Nat.lt_of_le_of_ne le eq
          · exact Nat.lt_of_le_of_lt le (hj b hb)
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · simp
          · exact hy b hb

theorem lookup_good {bs : List Bucket} (hp : bs.Pairwise (fun a b => a.1 < b.1))
    (b : Bucket) (hb : b ∈ bs) : contentsOf bs b.1 = b.2 := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    obtain ⟨j,ys⟩ := a
    obtain ⟨hj,ht⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hb with rfl|hb
    · simp [contentsOf]
    · have h : b.1 ≠ j := Ne.symm (Nat.ne_of_lt (hj b hb))
      simpa [contentsOf,List.lookup_cons,beq_eq_false_iff_ne.mpr h] using ih ht hb

theorem all_groups {bs : List Bucket} (hp : bs.Pairwise (fun a b => a.1 < b.1)) :
    grouped bs (weights bs) = bs.flatMap Prod.snd := by
  simp only [grouped,weights,List.flatMap_map]
  have aux (ys : List Bucket) (h : ∀ b ∈ ys, b ∈ bs) :
      (ys.flatMap fun b => contentsOf bs b.1) = ys.flatMap Prod.snd := by
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      rw [List.flatMap_cons,List.flatMap_cons,lookup_good hp b (h b (by simp)),
        ih (fun x hx => h x (by simp [hx]))]
  exact aux bs (fun _ h => h)

theorem mass_weights (bs : List Bucket) : mass (weights bs) = (bs.flatMap Prod.snd).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [mass,weights] at ih ⊢
    exact ih

theorem group_tag {tag : Entry → ℕ} {bs : List Bucket} (hg : good tag bs)
    {is : List Item} (hi : ∀ i ∈ is, i ∈ weights bs) {p : ℕ → Prop}
    (h : ∀ i ∈ is, p i.1) : ∀ x ∈ grouped bs is, p (tag x) := by
  intro x hx
  obtain ⟨i,hei,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hi i hei)
  change x ∈ contentsOf bs b.1 at hx
  rw [lookup_good hg.1 b hb] at hx
  rw [(hg.2 b hb).2 x hx]
  exact h _ hei

theorem three {xs l m u : List Entry} (tag : Entry → ℕ) (q : ℕ)
    (h : (l ++ m ++ u).Perm xs)
    (hl : ∀ x ∈ l, tag x < q) (hm : ∀ x ∈ m, tag x = q) (hu : ∀ x ∈ u, q < tag x) :
    l.Perm (xs.filter fun x => decide (tag x < q)) ∧
    m.Perm (xs.filter fun x => decide (tag x = q)) ∧
    u.Perm (xs.filter fun x => decide (q < tag x)) := by
  have full (ys : List Entry) (p : Entry → Prop) [DecidablePred p] (a : ∀ x ∈ ys, p x) :
      (ys.filter fun x => decide (p x)) = ys :=
    List.filter_eq_self.mpr (fun x hx => decide_eq_true (a x hx))
  have none (ys : List Entry) (p : Entry → Prop) [DecidablePred p] (a : ∀ x ∈ ys, ¬ p x) :
      (ys.filter fun x => decide (p x)) = [] :=
    List.filter_eq_nil_iff.mpr (fun x hx e => a x hx (of_decide_eq_true e))
  refine ⟨?_,?_,?_⟩
  · have a := h.filter (fun x => decide (tag x < q))
    rw [List.filter_append,List.filter_append,full l _ hl,
      none m (fun x => tag x < q) (fun x hx => by rw [hm x hx];exact Nat.lt_irrefl _),
      none u (fun x => tag x < q) (fun x hx => Nat.not_lt_of_ge (hu x hx).le)] at a
    simpa using a
  · have a := h.filter (fun x => decide (tag x = q))
    rw [List.filter_append,List.filter_append,full m _ hm,
      none l (fun x => tag x = q) (fun x hx => Nat.ne_of_lt (hl x hx)),
      none u (fun x => tag x = q) (fun x hx => Ne.symm (Nat.ne_of_lt (hu x hx)))] at a
    simpa using a
  · have a := h.filter (fun x => decide (q < tag x))
    rw [List.filter_append,List.filter_append,full u _ hu,
      none m (fun x => q < tag x) (fun x hx => by rw [hm x hx];exact Nat.lt_irrefl _),
      none l (fun x => q < tag x) (fun x hx => Nat.not_lt_of_ge (hl x hx).le)] at a
    simpa using a
end DynApproxIdx.Main.ErrataBuckets

open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting
theorem solution
    (tag : DynApproxIdx.Main.ErrataBuckets.Entry → ℕ)
    (db : List DynApproxIdx.Main.ErrataBuckets.Entry) (key : ℕ) :
    let bs := DynApproxIdx.Main.ErrataBuckets.bins tag db
    let route := DynApproxIdx.Main.ErrataBuckets.splitAt bs key
    let payload := fun parts : List DynApproxIdx.Main.GroupRouting.Piece => parts.flatMap fun part =>
      DynApproxIdx.Main.ErrataBuckets.grouped bs (DynApproxIdx.Main.GroupRouting.members part)
    let equal := route.equal.toList.flatMap fun item => DynApproxIdx.Main.ErrataBuckets.contentsOf bs item.1
    (payload route.lower).Perm (db.filter fun entry => decide (tag entry < key)) ∧
    equal.Perm (db.filter fun entry => decide (tag entry = key)) ∧
    (payload route.upper).Perm (db.filter fun entry => decide (key < tag entry)) ∧
    route.steps ≤ Nat.log 2 db.length+1 ∧ route.lower.length+route.upper.length ≤ 2*route.steps := by
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp];intros;omega)
      (by simp [cmp];intros;omega) db
    simpa only [cmp,decide_eq_true_eq] using h
  let bs := bins tag db
  have h : bs.flatMap Prod.snd = db.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
  have hp : (weights bs).Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_map.mpr h.2.1
  have pos : ∀ i ∈ weights bs, 0 < i.2 := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact List.length_pos_iff.mpr (h.2.2 b hb).1
  let f := Nat.log 2 (mass (weights bs)) + 1
  let g := DynApproxIdx.Main.ErrataBuckets.splitAt bs key
  obtain ⟨ec,sc⟩ := build_exact f (weights bs) pos (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) key
  obtain ⟨join,hl,hm,hu⟩ := route_correct key (build f (weights bs)) (ec.symm ▸ hp)
  rw [ec] at join
  change payload g.lower ++ g.equal.toList ++ payload g.upper = weights bs at join
  have joined : (grouped bs (payload g.lower) ++ grouped bs g.equal.toList ++
      grouped bs (payload g.upper)).Perm db := by
    have a := congrArg (grouped bs) join
    rw [all_groups h.2.1,h.1] at a
    simp only [grouped,List.flatMap_append] at a ⊢
    rw [a]
    exact List.mergeSort_perm db cmp
  obtain ⟨l,m,u⟩ := three tag key joined
    (group_tag h.2 (fun i hi => by rw [← join];simp [hi]) (p := fun n => n < key) hl)
    (group_tag h.2 (fun i hi => by rw [← join];simp [hi]) (p := fun n => n = key) hm)
    (group_tag h.2 (fun i hi => by rw [← join];simp [hi]) (p := fun n => key < n) hu)
  have bound : g.steps ≤ Nat.log 2 db.length + 1 := by
    have e : mass (weights bs) = db.length := by
      rw [mass_weights,h.1,(List.mergeSort_perm db cmp).length_eq]
    apply Nat.le_trans sc
    unfold f
    rw [e]
  simp only [payload, grouped,List.flatMap_assoc] at l u
  exact ⟨l,m,u,bound,pieces_bound key _⟩
