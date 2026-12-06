-- Prove2me | Definitions.hex_7d.hex_08.Def_SscSegments
-- name    : SscSegments
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:20.28697+00:00
-- url     : https://prove2.me/theorems/7d08ecea-543c-58d2-9cb1-64d833b7620c
-- title:
--   Offsets of consecutive bit strings
-- statement:
--   Map local positions to a concatenation of prescribed segment lengths.

import Definitions.hex_bb.hex_ee.Def_SscBlockDigits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Range

namespace Ssc.Segments

def offset (f : ℕ→ℕ) (j : ℕ) := (Finset.range j).sum f

@[simp] theorem zero (f : ℕ→ℕ) : offset f 0=0 := by simp [offset]
@[simp] theorem next (f : ℕ→ℕ) (j : ℕ) : offset f (j+1)=offset f j+f j := Finset.sum_range_succ f j

theorem increasing (f : ℕ→ℕ) : Monotone (offset f) := monotone_nat_of_le_succ (fun j=>by rw [next];omega)

theorem inside {f : ℕ→ℕ} {n j t : ℕ} (hj : j<n) (ht : t<f j) : offset f j+t<offset f n := by
  have h := increasing f (Nat.succ_le_of_lt hj)
  rw [next] at h
  omega

theorem distinct {f : ℕ→ℕ} {j k t u : ℕ} (ht : t<f j) (hu : u<f k)
    (eq : offset f j+t=offset f k+u) : j=k ∧ t=u := by
  have separate {a b c d : ℕ} (ab : a<b) (ac : c<f a) : offset f a+c<offset f b+d :=
    (inside ab ac).trans_le (Nat.le_add_right ..)
  obtain l|e|l := lt_trichotomy j k
  · exact ((separate (d:=u) l ht).ne eq).elim
  · subst k; exact ⟨rfl,Nat.add_left_cancel eq⟩
  · exact ((separate (d:=t) l hu).ne eq.symm).elim

theorem locate (f : ℕ→ℕ) {n i : ℕ} (hi : i<offset f n) :
    ∃j<n,∃t<f j,offset f j+t=i := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    by_cases old : i<offset f n
    · obtain ⟨j,hj,t,ht,eq⟩ := ih old
      exact ⟨j,by omega,t,ht,eq⟩
    · rw [next] at hi
      exact ⟨n,by omega,i-offset f n,by omega,by omega⟩

def concat {α : Type} (n : ℕ) (f : ℕ→List α) := (List.range n).flatMap f

@[simp] theorem concatNext {α : Type} (n : ℕ) (f : ℕ→List α) : concat (n+1) f=concat n f++f n := by simp [concat,List.range_succ]

theorem length {α : Type} (f : ℕ→List α) (n : ℕ) : (concat n f).length=offset (fun j=>(f j).length) n := by
  induction n with
  | zero => simp [concat]
  | succ j ih => rw [concatNext,List.length_append,ih,next]

theorem splitAt {α : Type} {n j : ℕ} (f : ℕ→List α) (hj : j<n) :
    ∃tail,concat n f=(concat j f++f j)++tail := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : j=n
    · subst j; exact ⟨[],by simp⟩
    · obtain ⟨t,ht⟩ := ih (by omega)
      exact ⟨t++f n,by rw [concatNext,ht,List.append_assoc]⟩

theorem select {n j : ℕ} (f : ℕ→List Bool) (hj : j<n) :
    BlockDigits.slice (concat n f) (offset (fun j=>(f j).length) j) (f j).length=f j := by
  obtain ⟨t,h⟩ := splitAt f hj
  rw [h,←length]
  exact BlockDigits.segment .. 

theorem offsetEq {n : ℕ} {f g : ℕ→ℕ} (h : ∀j<n,f j=g j) : offset f n=offset g n :=
  Finset.sum_congr rfl (fun j hj=>h j (Finset.mem_range.mp hj))

end Ssc.Segments


