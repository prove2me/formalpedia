-- Prove2me | solution 1 for DynApproxIdx.Main.factorial_two_sided_point_storage
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:00:28.65187+00:00
-- url     : https://prove2.me/submissions/2473a522-c1d2-4bfc-a9ce-c92dd156a84a

import Definitions.hex_72.hex_10.Def_DynApproxIdx_Main_TwoSidedPointStorage
import Theorems.hex_12.hex_fd.Thm_DynApproxIdx_Main_factorial_errata_coordinate_storage
open DynApproxIdx.Main ErrataDivergence ErrataBuckets TerminalPairs SubstitutionCoordinates IndexedErrata NestingEdits
open NestingSubstitutions StaticBucketStorage ErrataRankCharge TwoSidedPointStorage

private theorem index_count (ps : List Point) (id : ℕ) :
    (copyIndices ps id).length=ps.countP (fun p => decide (p.2.2=id)) := by
  let test := fun i : ℕ => ps[i]?.any (fun pt => decide (pt.2.2=id))
  change ((List.range ps.length).filter test).length=_
  rw [←List.countP_eq_length_filter]
  have range : (List.finRange ps.length).map Fin.val = List.range ps.length := by
    apply List.ext_getElem <;> simp
  rw [←range,List.countP_map]
  have target : ps=(List.finRange ps.length).map (fun i => ps[i]) := by apply List.ext_getElem <;> simp
  conv_rhs => rw [target]
  rw [List.countP_map]
  apply List.countP_congr
  intro i _
  simp [Function.comp_def,test,List.getElem?_eq_getElem i.isLt]
private theorem same_row (A B : ℕ → List ℕ) (ids : List ℕ) (id : ℕ) :
    (points ids A B).countP (fun p => decide (p.2.2=id)) =
      (ids.count id)*((A id).length*(B id).length) := by
  induction ids with
  | nil => simp [points]
  | cons x ids ih =>
    change ((A x).flatMap (fun a => (B x).map fun b => (a,b,x)) ++ points ids A B).countP _=_
    rw [List.countP_append,ih]
    by_cases h : x=id
    · subst x
      simp [List.countP_flatMap,List.countP_map,Function.comp_def,List.count_cons,Nat.add_mul,Nat.succ_mul,Nat.add_comm]
    · simp [List.countP_flatMap,List.countP_map,Function.comp_def,h,List.count_cons,Ne.symm h]
private theorem cap_row (mode : Bool) (k m id : ℕ) (ids : List ℕ) (key : ℕ → Word) (L : ℕ)
    (unique : ids.Nodup) (hk : k≤L) (hl : rank ids.length ≤ L) :
    (coordinateList mode k m (dictionary ids key) id).length * k.factorial ≤ (196*L)^k := by
  have c := (factorial_errata_coordinate_storage mode k m id (dictionary ids key) L hk (by simpa [dictionary] using hl)).2
  have mult : copiesOf id (dictionary ids key)=ids.count id := by
    simp only [dictionary,copiesOf,List.countP_map,Function.comp_def,List.count_eq_countP]
    apply List.countP_congr;intro x _;simp
  have one := List.nodup_iff_count_le_one.mp unique id
  rw [mult] at c
  rw [mul_pow]
  exact c.trans (by simpa using Nat.mul_le_mul_right (196^k*L^k) one)

private theorem list_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum=∑ i ∈ Finset.range n,f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,Finset.sum_range_succ]

private theorem convolution (k Z : ℕ) (f g : ℕ → ℕ)
    (a : ∀ i≤k,f i*i.factorial ≤ Z^i) (b : ∀ i≤k,g i*i.factorial ≤ Z^i) :
    (∑ i ∈ Finset.range (k+1),f i*g (k-i))*k.factorial ≤ (2*Z)^k := by
  rw [Finset.sum_mul]
  have per (i : ℕ) (hi : i≤k) : f i*g (k-i)*k.factorial ≤ k.choose i * Z^k := by
    rw [←Nat.choose_mul_factorial_mul_factorial hi]
    have h := Nat.mul_le_mul_left (k.choose i) (Nat.mul_le_mul (a _ hi) (b (k-i) (by omega)))
    rw [←pow_add,show i+(k-i)=k by omega] at h
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  calc
    _ ≤ ∑ i∈Finset.range (k+1),k.choose i*Z^k := Finset.sum_le_sum (fun i hi => per i (by have := Finset.mem_range.mp hi;omega))
    _ = _ := by rw [←Finset.sum_mul,Nat.sum_range_choose,mul_pow]

private theorem row_total (A B : ℕ → List ℕ) (ids : List ℕ) :
    (points ids A B).length=(ids.map (fun x => (A x).length*(B x).length)).sum := by simp [points,List.length_flatMap]

private theorem sum_bound {α : Type} (ls : List α) (f : α → ℕ) (n : ℕ)
    (h : ∀ a∈ls,f a≤n) : (ls.map f).sum≤ls.length*n := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h a (by simp);have := ih (fun x hx => h _ (by simp [hx]));omega
private theorem distribute {α : Type} (ls : List α) (f : α → ℕ → ℕ) (k : ℕ) :
    ∑ i∈Finset.range (k+1),(ls.map (fun x => f x i)).sum =
      (ls.map (fun x => ∑ i∈Finset.range (k+1),f x i)).sum := by
  induction ls with
  | nil => simp
  | cons h ls ih => simp [Finset.sum_add_distrib,ih]
private theorem scale {α : Type} (ls : List α) (f : α → ℕ) (c : ℕ) :
    (ls.map f).sum*c=(ls.map (fun x => f x*c)).sum := by induction ls <;> simp_all [Nat.add_mul]

theorem solution (substitutions : Bool) (ids : List ℕ) (left right : ℕ → Word) (m k L : ℕ)
    (unique : ids.Nodup) (hk : k≤L) (hl : rank ids.length ≤ L) :
    (∀ id, (erasures substitutions ids left right m k id).length*k.factorial ≤ 392^k*L^k) ∧
    (∑ i∈Finset.range (k+1),(planeFor substitutions ids left right m k i).length)*k.factorial ≤
      ids.length*(392^k*L^k) := by
  let A := fun id i => coordinateList substitutions i m (dictionary ids left) id
  let B := fun id i => coordinateList substitutions i m (dictionary ids right) id
  let H := fun id i => (A id i).length*(B id (k-i)).length
  have row (id : ℕ) : (∑ i∈Finset.range (k+1), H id i)*k.factorial ≤ 392^k*L^k := by
    have cap := convolution k (196*L) (fun i => (A id i).length) (fun i => (B id i).length)
      (fun i hi => cap_row substitutions i m id ids left L unique (hi.trans hk) hl)
      (fun i hi => cap_row substitutions i m id ids right L unique (hi.trans hk) hl)
    rw [show 2*(196*L)=392*L by ring,mul_pow] at cap
    exact cap
  have pp (i : ℕ) : planeFor substitutions ids left right m k i=points ids (fun id => A id i) (fun id => B id (k-i)) := by cases substitutions <;> rfl
  constructor
  · intro id
    have pop := List.nodup_iff_count_le_one.mp unique id
    have er (i : ℕ) : (copyIndices (planeFor substitutions ids left right m k i) id).length ≤ H id i := by
      rw [index_count,pp,same_row]
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (H id i) pop
    apply le_trans _ (row id)
    apply Nat.mul_le_mul_right
    simp only [erasures,List.length_flatMap,List.length_map,list_sum]
    exact Finset.sum_le_sum (fun i _ => er i)
  · have total (i : ℕ) : (planeFor substitutions ids left right m k i).length = (ids.map (fun id => H id i)).sum := by rw [pp,row_total]
    simp_rw [total]
    rw [distribute,scale]
    exact sum_bound _ _ _ (fun id _ => row id)
