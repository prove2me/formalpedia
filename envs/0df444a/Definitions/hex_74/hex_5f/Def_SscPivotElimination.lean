-- Prove2me | Definitions.hex_74.hex_5f.Def_SscPivotElimination
-- name    : SscPivotElimination
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:19.534722+00:00
-- url     : https://prove2.me/theorems/745f3f60-2ec3-5943-9022-6ae40062fd29
-- title:
--   Correctness and size of the packed pivot table
-- statement:
--   Iterated elimination returns the pivots of Newton interpolation in the order used for reconstruction, with polynomial workspace.

import Definitions.hex_a0.hex_f0.Def_SscPivotOuter

namespace Ssc.D1.PivotTable

open WordCode WordCode.Block WordRing WordPlan CoefficientProgram

private theorem popData {v A w d p} {K : Kernel v} {params : Store v} {enc : A→List Bool} {one : A}
    {xs saved : List (A×A)} {s : Store ((v+32)+32)} (h : Data K params enc one w d p xs saved s) (rest : List Bool) :
    Data K params enc one w d p xs saved (Function.update s (outer v 4) rest) := by
  let t := Function.update s (outer v 4) rest
  have keep (j : Reg) (ne_ : j≠4) : t (outer v j)=s (outer v j) := Function.update_of_ne ((outer v).injective.ne ne_) _ _
  have env (j : Fin v) (hj : j∈K.settings) : t (parameter j)=params j :=
    (show t (parameter j)=s (parameter j) from Function.update_of_ne (ao j 4) _ _).trans (h.env j hj)
  obtain ⟨a,ha⟩ := h.active
  obtain ⟨b,hb⟩ := h.pivots
  refine ⟨env,(congrArg List.length (keep 5 (by decide))).trans h.width,(congrArg List.length (keep 6 (by decide))).trans h.prec,
    (congrArg List.length (keep 7 (by decide))).trans h.degree,(keep 8 (by decide)).trans h.unit,?_,
    ⟨a,(keep 1 (by decide)).trans ha⟩,⟨b,(keep 2 (by decide)).trans hb⟩,?_⟩
  · change _≤(t (outer v 0)).length; rw [keep 0 (by decide)]; exact h.room
  · change (t (outer v 2)).length≤(t (outer v 0)).length; rw [keep 2 (by decide),keep 0 (by decide)]; exact h.bounded

private theorem headStep {v} (b : Block v) (i : Fin v) (h : i∉b.writes) (s : Store v)
    (x : Bool) (xs : List Bool) (at_ : s i=x::xs) :
    (times i b h).proc.result s=(times i b h).proc.result (b.proc.result (Function.update s i xs)) :=
  (Proc.repeat_step i b.proc (b.frame _ h) s x xs at_).1

attribute [local irreducible] PivotTable.step

theorem iterate {v A w p d} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (one : A) (n : ℕ) (xs saved : List (A×A))
    (marks : List Bool) (s : Store ((v+32)+32)) (h : Data K params enc one w d p xs saved s)
    (num : xs.length=n) (size : marks.length=n) (count : s (outer v 4)=marks) :
    Data K params enc one w d p [] (NewtonTable.eliminate ops (DifferenceProgram.reciprocal ops one d p) n xs saved)
      ((rounds K).proc.result s) := by
  induction n generalizing xs saved marks s with
  | zero =>
    have e : marks=[] := List.length_eq_zero_iff.mp size
    have x : xs=[] := List.length_eq_zero_iff.mp num
    have stop : (rounds K).proc.result s=s := (Proc.repeat_empty _ _ ((step K).frame _ (guard K)) s (count.trans e)).1
    rw [stop,NewtonTable.eliminate]
    exact x ▸ h
  | succ n ih =>
    cases xs with
    | nil => simp at num
    | cons x xs =>
      cases marks with
      | nil => simp at size
      | cons b bs =>
        let a := Function.update s (outer v 4) bs
        let t := (step K).proc.result a
        have eq : bs.length=xs.length := by simpa using size.trans num.symm
        have rest := stepValue K params ops enc fixed valid one x xs saved a (popData h bs)
          ((congrArg List.length (show a (outer v 4)=bs from Function.update_self ..)).trans eq)
        have cnt : t (outer v 4)=bs := ((step K).frame _ (guard K) a).trans (Function.update_self ..)
        have move : (rounds K).proc.result s=(rounds K).proc.result t := headStep (step K) (outer v 4) (guard K) s b bs count
        rw [move,NewtonTable.eliminate]
        exact ih _ (x::saved) bs t rest (by simpa using Nat.succ.inj num) (Nat.succ.inj size) cnt

theorem correct {v A w p d} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (one : A) (xs : List (A×A))
    (s : Store ((v+32)+32)) (env : ∀j∈K.settings,s (parameter j)=params j) (raw : s (outer v 0)=packed enc xs)
    (num : (s (outer v 3)).length=xs.length) (w' : (s (outer v 5)).length=w)
    (p' : (s (outer v 6)).length=p) (d' : (s (outer v 7)).length=d) (on : s (outer v 8)=enc one) :
    (forward K).proc.result s (outer v 2)=
      packed enc (NewtonTable.eliminate ops (DifferenceProgram.reciprocal ops one d p) xs.length xs []) := by
  let a := (setupBuffers v).proc.result s
  have same (j : Reg) (h : j∉([1,2,4]:List Reg)) : a (outer v j)=s (outer v j) := by
    exact (setupBuffers v).frame _ (by simpa [setupBuffers,series,seq,skip,clear,assign,and_left_comm,and_comm,and_assoc] using h) s
  have hr : a (outer v 1)=packed enc xs := by simp (disch := decide) [a,setupBuffers,series,seq,skip,assign,clear,outerUpdate,raw]
  have empty : a (outer v 2)=[] := by simp (disch := decide) [a,setupBuffers,series,seq,skip,assign,clear,outerUpdate]
  have cnt : a (outer v 4)=s (outer v 3) := by simp (disch := decide) [a,setupBuffers,series,seq,skip,assign,clear,outerUpdate]
  have initial : Data K params enc one w d p xs [] a := by
    refine ⟨fun j hj=>((setupBuffers v).frame _ (by simp [setupBuffers,series,seq,skip,clear,assign]) s).trans (env j hj),
      (congrArg List.length (same 5 (by decide))).trans w',(congrArg List.length (same 6 (by decide))).trans p',
      (congrArg List.length (same 7 (by decide))).trans d',(same 8 (by decide)).trans on,?_,⟨[],by simpa⟩,
      ⟨[],empty⟩,by simp [empty]⟩
    rw [same 0 (by decide),raw,packLength enc fixed]; simp
  let out := NewtonTable.eliminate ops (DifferenceProgram.reciprocal ops one d p) xs.length xs []
  let t := (rounds K).proc.result a
  have final_ : Data K params enc one w d p [] out t := iterate K params ops enc fixed valid one xs.length xs [] _ a initial rfl num cnt
  obtain ⟨tail,output⟩ := final_.pivots
  have len : out.length=xs.length := by simp [out,NewtonTable.size]
  have cap : t (outer v 0)=s (outer v 0) :=
    ((rounds K).frame _ (by
      unfold rounds
      simp only [times,Finset.mem_insert,oo,not_or]
      refine ⟨by decide,?_⟩
      have free : outer v 0∉(seq (save v) (refresh K)).writes := by simp (disch := decide) [seq,saveWrites,refreshPorts]
      simpa only [PivotTable.step] using free) a).trans (same 0 (by decide))
  have ht := final_.bounded
  rw [output,List.length_append,cap,raw,packLength enc fixed,packLength enc fixed,len] at ht
  have zero : tail=[] := List.length_eq_zero_iff.mp (by omega)
  change t (outer v 2)=packed enc out
  simpa only [zero,List.append_nil] using output

end Ssc.D1.PivotTable


