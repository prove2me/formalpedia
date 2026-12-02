-- Prove2me | solution 1 for FixedMachinePrec.two_pass_gap_origin
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T09:22:15.017544+00:00
-- url     : https://prove2.me/submissions/f66b11e9-2b9a-4038-ae3f-4d1848ff26ab

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator


open FixedMachinePrec



private theorem chain_on_boundaries {α} {R : α → α → Prop} {l : List α} (hl : l.IsChain R) {a b} (hab : (a,b) ∈ l.zip l.tail) : R a b := by
  cases l with
  | nil => simp at hab
  | cons z zs =>
    induction zs generalizing z with
    | nil => simp at hab
    | cons w ws ih =>
      rcases List.mem_cons.mp hab with eq | h
      · cases eq;exact (List.isChain_cons_cons.mp hl).1
      · exact ih _ (List.isChain_cons_cons.mp hl).2 h



set_option maxHeartbeats 2000000 in
theorem solution {N : ℕ} (V U : List (Finset (Fin N))) (v : ℕ) (vp : 1 ≤ v) (vh : v ≤ V.length) (ulen : U.length=V.length-v)
    (first second : List ℕ) (last : ℕ) (ord : (0::first).Pairwise (· < ·)) (ord₂ : (0::second).Pairwise (· < ·))
    (end₁ : (0::first).getLast?=some v) (end₂ : (0::second).getLast?=some last) (lim : ∀ j ∈ second, j ≤ U.length)
    (R T : ℕ → ℕ → Prop) (w₁ : (0::first).IsChain R) (w₂ : (0::second).IsChain T) :
    let s := U ++ (V.take v).reverse
    let ts := second ++ first.reverse.map (fun j => V.length+1-j)
    ∀ X∈gaps s ts,
      (∃ a b, a < b ∧ b ≤ v ∧ R a b ∧ X = slotsBetween V a b) ∨
      (∃ a b, a < b ∧ b ≤ U.length+1 ∧ ((b ≤ U.length ∧ T a b) ∨ (a=last ∧ b=U.length+1)) ∧ X=slotsBetween U a b) := by
  let r (i : ℕ) := V.length+1-i
  let s := U ++ (V.take v).reverse
  let ts := second ++ first.reverse.map r
  have vl : (V.take v).length=v := by simp [vh]
  have sl : s.length=V.length := by simp only [s,List.length_append,List.length_reverse,vl];omega
  have f0 : ∀ x∈0::first, x ≤ v := by
    intro x hx;obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have e : (0::first)[(0::first).length-1]=v := by simpa [List.getLast?_eq_getElem?] using end₁
    rw [← e];by_cases eq : i=(0::first).length-1
    · simp [eq]
    · exact (List.pairwise_iff_getElem.mp ord _ _ hi (by simp) (by omega)).le
  let good i j := (∃ a b, a<b ∧ b≤v ∧ R a b ∧ i=r b ∧ j=r a) ∨
    (i<j ∧ j≤U.length+1 ∧ ((j≤U.length ∧ T i j) ∨ (i=last ∧ j=U.length+1)))
  have rev : ((0::first).reverse.map r).IsChain good := by
    apply (List.isChain_map r).mpr;apply List.isChain_reverse.mpr;apply List.isChain_iff_getElem.mpr
    intro i hi;have h : i<(0::first).length := by omega
    exact Or.inl ⟨_,_,List.pairwise_iff_getElem.mp ord _ _ h hi (by omega),f0 _ (List.getElem_mem hi),List.isChain_iff_getElem.mp w₁ i hi,rfl,rfl⟩
  have front : (0::second).IsChain good := by
    apply List.isChain_iff_getElem.mpr;intro i hi
    have h : i<(0::second).length := by omega
    have mem : (0::second)[i+1] ∈ second := List.getElem_mem (by simpa using hi)
    exact Or.inr ⟨List.pairwise_iff_getElem.mp ord₂ _ _ h hi (by omega),(lim _ mem).trans (Nat.le_succ _),Or.inl ⟨lim _ mem,List.isChain_iff_getElem.mp w₂ i hi⟩⟩
  have hlast : last ≤ U.length := by
    have mem : last ∈ 0::second := List.mem_of_mem_getLast? (by simp [end₂]);rcases List.mem_cons.mp mem with e|h;omega;exact lim _ h
  have all := front.append rev (by
    intro a ha b hb; have ea : a=last := by simpa [end₂,eq_comm] using ha
    have eb : r v=b := by simpa only [List.head?_map,List.head?_reverse,end₁,Option.map_some,Option.mem_some_iff] using hb
    subst a;subst b;right;dsimp [r];omega)
  dsimp only;intro X hX;obtain ⟨⟨i,j⟩,ij,rfl⟩ := List.mem_map.mp hX
  have size : (U ++ (V.take v).reverse).length=V.length := sl
  rw [size] at ij
  have listEq : (0::second) ++ (0::first).reverse.map r = 0 :: ts ++ [V.length+1] := by simp [ts,List.append_assoc,r]
  rw [listEq] at all
  rcases chain_on_boundaries all ij with ⟨a,b,ab,bv,hab,rfl,rfl⟩ | ⟨ab,bmax,origin⟩
  · left;refine ⟨a,b,ab,bv,hab,?_⟩
    ext x;simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_range,Finset.mem_filter]
    constructor
    · rintro ⟨i,⟨hi,lo,up⟩,hx⟩
      change i<s.length at hi;change r b < i+1 at lo;change i+1<r a at up
      have ii : U.length ≤ i := by dsimp [r] at lo;omega
      let k := V.length-1-i
      have kv : k<v := by dsimp [k];omega
      have jl : i-U.length<(V.take v).reverse.length := by simp only [List.length_reverse,vl];omega
      have pos : (V.take v).length-1-(i-U.length)=k := by dsimp [k];omega
      change x ∈ s.getD i ∅ at hx
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hx
      refine ⟨k,⟨by omega,by dsimp [r] at lo up;dsimp [k];omega,by dsimp [r] at lo up;dsimp [k];omega⟩,?_⟩
      simpa only [s,Option.getD_some,List.getElem_append_right ii,List.getElem_reverse,pos,List.getElem_take,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show k<V.length by omega)] using hx
    · rintro ⟨k,⟨hk,lo,up⟩,hx⟩
      let i := V.length-1-k
      have ii : U.length ≤ i := by dsimp [i];omega
      have hi : i<s.length := by dsimp [i];omega
      have pos : (V.take v).length-1-(i-U.length)=k := by dsimp [i];omega
      refine ⟨i,⟨hi,by dsimp [r,i];omega,by dsimp [r,i];omega⟩,?_⟩
      change x ∈ s.getD i ∅
      simpa only [s,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i<(U++(V.take v).reverse).length from hi),Option.getD_some,List.getElem_append_right ii,List.getElem_reverse,pos,List.getElem_take,List.getElem?_eq_getElem hk] using hx
  · right; refine ⟨i,j,ab,bmax,origin,?_⟩
    ext x;simp only [slotsBetween,Finset.mem_biUnion,Finset.mem_range,Finset.mem_filter]
    constructor <;> rintro ⟨k,⟨hk,lo,up⟩,hx⟩
    · have ku : k<U.length := by omega
      refine ⟨k,⟨ku,lo,up⟩,?_⟩
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left ku] using hx
    · have ku : k<s.length := by omega
      exact ⟨k,⟨ku,lo,up⟩,by simpa [List.getD_eq_getElem?_getD,List.getElem?_append_left hk] using hx⟩
