-- Prove2me | solution 1 for DynApproxIdx.Main.ordered_errata_group_routing
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:59:26.142428+00:00
-- url     : https://prove2.me/submissions/b94bf05d-65c5-4c1b-9bb5-cab9a930a9a2

import Definitions.hex_9d.hex_41.Def_DynApproxIdx_Main_ErrataGroupRouting
open DynApproxIdx.Main.WeightedGroups

private theorem mass_cons (x : Item) (xs : List Item) : mass (x::xs) = x.2+mass xs := by simp [mass]
private theorem mass_cat (xs ys : List Item) : mass (xs++ys)=mass xs+mass ys := by simp [mass]

private theorem split_ok (xs : List Item) (q : ℕ) (hq : q < mass xs) :
    ∃ a t b, split xs q=(a,some t,b) ∧ xs=a++t::b ∧ mass a ≤ q ∧ q < mass a+t.2 := by
  induction xs generalizing q with
  | nil => simp [mass] at hq
  | cons x xs ih =>
    rw [mass_cons] at hq
    by_cases h : q < x.2
    · exact ⟨[],x,xs,by simp [split,h],rfl,by simp [mass],by simpa [mass] using h⟩
    · obtain ⟨a,t,b,e,parts,le,lt⟩ := ih (q-x.2) (by omega)
      exact ⟨x::a,t,b,by simp [split,h,e],by rw [parts];rfl,by rw [mass_cons];omega,by rw [mass_cons];omega⟩

private def balanced : Tree → Prop
  | .empty => True
  | .node a t b =>
    let w := mass (contents a)+t.2+mass (contents b)
    2*mass (contents a) ≤ w ∧ 2*mass (contents b) ≤ w ∧ balanced a ∧ balanced b

private theorem construct (f : ℕ) (xs : List Item) (pos : ∀ x∈xs, 0 < x.2) (cap : mass xs < 2^f) :
    contents (build f xs)=xs ∧ balanced (build f xs) := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl,trivial⟩
    | cons x xs => have p := pos x (.head _);rw [mass_cons,pow_zero] at cap;omega
  | succ f ih =>
    by_cases h : xs=[]
    · subst xs;exact ⟨rfl,trivial⟩
    · have hp : 0 < mass xs := by
        cases xs with
        | nil => contradiction
        | cons x xs => have p := pos x (.head _);rw [mass_cons];omega
      obtain ⟨a,t,b,e,parts,le,lt⟩ := split_ok xs (mass xs/2) (by omega)
      have mw : mass xs = mass a+t.2+mass b := by conv_lhs => rw [parts,mass_cat,mass_cons,←Nat.add_assoc]
      have al : 2*mass a ≤ mass xs := by omega
      have bl : 2*mass b ≤ mass xs := by omega
      rw [pow_succ] at cap
      obtain ⟨ae,ag⟩ := ih a (fun x mem => pos x (parts ▸ List.mem_append_left _ mem)) (by omega)
      obtain ⟨be,bg⟩ := ih b (fun x mem => pos x (parts ▸ List.mem_append_right _ (.tail _ mem))) (by omega)
      simp only [build,e,contents,balanced,ae,be,←mw]
      exact ⟨by simpa using parts.symm,al,bl,ag,bg⟩

open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting

private theorem routing (q : ℕ) (g : Tree) (bal : balanced g)
    (pos : ∀ i∈contents g, 0 < i.2)
    (sorted : (contents g).Pairwise fun i j => i.1 < j.1) :
    let r := route q g
    r.lower.flatMap members ++ r.equal.toList ++ r.upper.flatMap members = contents g ∧
    (∀ i∈r.lower.flatMap members, i.1 < q) ∧ (∀ i∈r.equal.toList, i.1 = q) ∧
    (∀ i∈r.upper.flatMap members, q < i.1) ∧
    r.lower.length + r.upper.length ≤ 2*r.steps ∧
    (∀ i∈r.equal.toList, i.2*2^r.steps ≤ 2*mass (contents g)) ∧
    2^r.steps ≤ max 1 (2*mass (contents g)) := by
  induction g with
  | empty => simp [route,contents,mass]
  | node a t b ihL ihR =>
    have eq : contents (.node a t b) = contents a ++ t :: contents b := by simp [contents]
    rw [eq] at pos sorted
    obtain ⟨sa,stb,ab⟩ := List.pairwise_append.mp sorted
    obtain ⟨tb,sb⟩ := List.pairwise_cons.mp stb
    have at' (x : Item) (hx : x∈contents a) := ab x hx t (.head _)
    have pt := pos t (List.mem_append_right _ (.head _))
    have mw : mass (contents (.node a t b)) = mass (contents a)+t.2+mass (contents b) := by
      rw [eq,mass_cat,mass_cons,Nat.add_assoc]
    obtain ⟨al,bl,ag,bg⟩ := bal
    by_cases h : q < t.1
    · obtain ⟨part,low,equ,high,len,exactCost,cost⟩ :=
        ihL ag (fun x hx => pos x (List.mem_append_left _ hx)) sa
      simp only [route,if_pos h,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,members,
        List.append_nil,List.singleton_append,List.length_append,List.length_cons,List.length_nil,
        pow_succ,mw]
      refine ⟨?_,low,equ,?_,by omega,?_,by omega⟩
      · simpa [List.append_assoc,eq] using congrArg (· ++ t::contents b) part
      · intro x hx
        rcases List.mem_append.mp hx with before|tail
        · exact high x before
        · rcases List.mem_cons.mp tail with rfl|hx
          · exact h
          · exact lt_trans h (tb x hx)
      · intro x hx;rw [←Nat.mul_assoc];have := exactCost x hx;omega
    · by_cases j : t.1 < q
      · obtain ⟨part,low,equ,high,len,exactCost,cost⟩ :=
          ihR bg (fun x hx => pos x (List.mem_append_right _ (.tail _ hx))) sb
        simp only [route,if_neg h,if_pos j,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,members,
          List.append_nil,List.length_append,List.length_cons,List.length_nil,pow_succ,mw]
        refine ⟨?_,?_,equ,high,by omega,?_,by omega⟩
        · simpa [List.append_assoc,eq] using congrArg (fun l => contents a ++ t::l) part
        · intro x hx
          rcases List.mem_append.mp hx with early|late
          · rcases List.mem_append.mp early with ax|tx
            · exact lt_trans (at' _ ax) j
            · simpa using (List.mem_singleton.mp tx ▸ j)
          · exact low x late
        · intro x hx;rw [←Nat.mul_assoc];have := exactCost x hx;omega
      · have same : t.1 = q := by omega
        simp only [route,if_neg h,if_neg j,List.flatMap_cons,List.flatMap_nil,List.append_nil,
          Option.toList_some,members,List.length_singleton,pow_one,eq,List.singleton_append,mass_cat,mass_cons]
        refine ⟨by simp,fun x hx => by simpa [same] using at' x hx,?_,fun x hx => by simpa [same] using tb x hx,
          by decide,?_,by omega⟩
        · intro x hx;obtain rfl := List.mem_singleton.mp hx;exact same
        · intro x hx;obtain rfl := List.mem_singleton.mp hx;omega

theorem solution (xs : List Item) (pos : ∀ x∈xs, 0 < x.2)
    (sorted : xs.Pairwise fun i j => i.1 < j.1) (q : ℕ) :
    let t := build (Nat.log 2 (mass xs)+1) xs
    let r := route q t
    r.lower.flatMap members ++ r.equal.toList ++ r.upper.flatMap members = xs ∧
    (∀ i∈r.lower.flatMap members, i.1 < q) ∧ (∀ i∈r.equal.toList, i.1 = q) ∧
    (∀ i∈r.upper.flatMap members, q < i.1) ∧
    r.lower.length + r.upper.length ≤ 2*r.steps ∧
    (∀ i∈r.equal.toList, i.2*2^r.steps ≤ 2*mass xs) ∧
    2^r.steps ≤ max 1 (2*mass xs) := by
  obtain ⟨e,bal⟩ := construct _ xs pos (Nat.lt_pow_succ_log_self (by decide) _)
  apply (by simpa only [e] using routing q _ bal : _ → _ → _) pos sorted
