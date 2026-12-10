-- Prove2me | solution 1 for DynApproxIdx.Main.native_compose_query_side_visits
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:49:57.917842+00:00
-- url     : https://prove2.me/submissions/0d5e8c2a-ce58-4da8-a8b6-c58ff94330b0

import Definitions.hex_15.hex_7d.Def_DynApproxIdx_Main_NativeSideVisitComposition

open DynBrooks DynApproxIdx.Main TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSideVisitComposition

theorem solution : NativeSideVisitComposition.Spec := by
  intro w p perm temp ω coin xs
  dsimp only
  induction xs generalizing temp coin with
  | nil=>simp [visit]
  | cons i xs ih=>
    let a:=perm i
    let t:=temp i
    let before:=a.or t
    let value:=chosen before (ω coin)
    let next:=if a.isSome then temp else Function.update temp i (some value)
    let bitLog:=extra p i a.isSome t.isSome
    obtain ⟨combine,keep,other,length,addresses⟩:=ih next (coin+draws before)
    let out:=visit p perm ω xs next (coin+draws before)
    have one : visit p perm ω (i::xs) temp coin=⟨out.cache,out.coins,bitLog++out.log⟩ := rfl
    have same (j : ℕ) (no:j≠i) : next j=temp j := by unfold next;split <;> simp [Function.update_of_ne no]
    rw [one]
    dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro ys
      rw [List.cons_append]
      change
        Final.mk (visit p perm ω (xs++ys) next (coin+draws before)).cache
          (visit p perm ω (xs++ys) next (coin+draws before)).coins
          (bitLog++(visit p perm ω (xs++ys) next (coin+draws before)).log)=_
      rw [combine]
      simp only [out,List.append_assoc]
    · intro j b eq
      apply keep _ _
      by_cases ji:j=i
      · subst j
        cases seen : perm i with
        | none =>
          have h : temp i=some b := by simpa [seen] using eq
          simp [next,a,seen,before,t,h,value,chosen]
        | some z=>simpa [seen] using eq
      · rw [same _ ji];exact eq
    · intro j no
      have hi:j≠i ∧ j∉xs := by simpa only [List.mem_cons,not_or] using no
      exact (other j hi.2).trans (same j hi.1)
    · have h : bitLog.length≤2 := by cases ha:perm i <;> cases ht:temp i <;> simp [bitLog,a,t,extra,ha,ht]
      change out.log.length≤2*xs.length at length
      rw [List.length_append,List.length_cons];omega
    · intro addr ha
      rcases List.mem_append.mp ha with begin|later
      · have hb : addr=p.querySide+i ∨ addr=p.queryFlag+i := by cases ha:perm i <;> cases ht:temp i <;> simpa [bitLog,a,t,extra,ha,ht] using begin
        exact ⟨i,List.mem_cons_self,hb⟩
      · obtain ⟨j,hj,h⟩:=addresses _ later
        exact ⟨j,List.mem_cons_of_mem _ hj,h⟩
