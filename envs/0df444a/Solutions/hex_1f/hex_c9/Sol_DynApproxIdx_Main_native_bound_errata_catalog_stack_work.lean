-- Prove2me | solution 1 for DynApproxIdx.Main.native_bound_errata_catalog_stack_work
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:38.464377+00:00
-- url     : https://prove2.me/submissions/ccb50773-5ca0-450e-b607-f98558beefb9

import Definitions.hex_27.hex_16.Def_DynApproxIdx_Main_NativeErrataCatalogStack
import Theorems.hex_ea.hex_2b.Thm_DynApproxIdx_Main_native_prune_empty_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCatalogStack
open DynApproxIdx.Main.NativeErrataCatalogTasks (Task advance)
open DynApproxIdx.Main.NativeErrataPruneCatalogTasks (active keep data catalogs prune)
open DynApproxIdx.Main.ErrataBuckets (Entry)

private theorem byCatalogs (edit : Bool) (ts : List Task) :
    potential edit ts ≤ 2*(ts.flatMap (catalogs edit)).length := by
  induction ts with
  | nil => simp [potential]
  | cons t ts ih =>
    have use : credit edit t ≤ 2*(catalogs edit t).length := Nat.sub_le ..
    change credit edit t+potential edit ts ≤ 2*((catalogs edit t)++ts.flatMap (catalogs edit)).length
    rw [List.length_append]
    omega

private theorem emittedLayer (edit : Bool) (k low m : ℕ) (rows : List Entry)
    (live : active (.layer k low m rows)=true) : 0 < (prune edit (.layer k low m rows)).1.length := by
  have keepRows : keep rows=true := live
  cases m <;> simp [prune,live,advance,keepRows]

private theorem creditDrop (edit : Bool) (t : Task) (live : active t=true) :
    potential edit (prune edit t).2 < credit edit t := by
  have promise := native_prune_empty_errata_catalog_tasks.1 edit t
  let next:=prune edit t
  have split : (catalogs edit t).length=next.1.length+(next.2.flatMap (catalogs edit)).length := by
    rw [promise.1,List.length_append]
  have rc : penalty t ≤ 1 := by cases t <;> simp [penalty]
  have bound := byCatalogs edit next.2
  have emit (nonzero : 0 < next.1.length) : potential edit next.2 < credit edit t := by
    unfold credit
    omega
  cases t with
  | root k m rows =>
    cases k with
    | zero =>
      apply emit
      have before : keep rows=true := live
      have sorted : keep (rows.mergeSort fun a b=>a.2≤b.2)=true := by
        simp [keep] at before ⊢
        intro empty
        apply before
        have len := congrArg List.length empty
        exact List.length_eq_zero_iff.mp (by simpa using len)
      simp [next,prune,live,advance,sorted]
    | succ k =>
      let child:=Task.layer k (m+(if edit then 1 else 0)) m rows
      have childLive : active child=true := live
      have enq : next.2=[child] := by simp [next,prune,live,advance,child,childLive]
      have emitted : next.1=[] := by simp [next,prune,live,advance]
      have terminal : (catalogs edit (.root (k+1) m rows)).length=(catalogs edit child).length := by
        rw [emitted,enq] at split
        simpa using split
      have populated : 0 < (catalogs edit child).length := by
        have childDecomp := (native_prune_empty_errata_catalog_tasks.1 edit child).1
        rw [childDecomp,List.length_append]
        exact (emittedLayer edit k _ m rows childLive).trans_le (Nat.le_add_right ..)
      change potential edit next.2 < credit edit (.root (k+1) m rows)
      rw [enq]
      change credit edit child+0 < 2*(catalogs edit (.root (k+1) m rows)).length-0
      rw [terminal]
      change 2*(catalogs edit child).length-1+0 < 2*(catalogs edit child).length-0
      omega
  | layer k low m rows => exact emit (emittedLayer edit k low m rows live)

private theorem lengthFlat (lists : List (List Entry)) (live : ∀u∈lists,keep u=true) : lists.length ≤ lists.flatten.length := by
  induction lists with
  | nil => simp
  | cons rows rest ih =>
    have nz : 0 < rows.length := by
      have has:=live rows (by simp)
      cases rows <;> simp [keep] at has ⊢
    have later := ih (fun x mem=>live x (List.mem_cons_of_mem _ mem))
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem solution : NativeErrataCatalogStack.Spec := by
  refine ⟨creditDrop,?_,?_⟩
  · intro edit ts fuel
    induction fuel generalizing ts with
    | zero =>
      intro live bound
      cases ts with
      | nil => rfl
      | cons t ts =>
        have positive := creditDrop edit t (live t (by simp))
        change credit edit t+potential edit ts ≤ 0 at bound
        omega
    | succ fuel ih =>
      intro live bound
      cases ts with
      | nil => rfl
      | cons t ts =>
        let next:=prune edit t
        obtain ⟨decomp,child⟩:=native_prune_empty_errata_catalog_tasks.1 edit t
        have nextLive (u : Task) (atStack : u∈next.2++ts) : active u=true := by
          rcases List.mem_append.mp atStack with issued | earlier
          · exact (child u issued).1
          · exact live u (List.mem_cons_of_mem _ earlier)
        have nextBudget : potential edit (next.2++ts) ≤ fuel := by
          have use := creditDrop edit t (live t (by simp))
          change potential edit next.2 < credit edit t at use
          change credit edit t+potential edit ts ≤ fuel+1 at bound
          simp only [potential,List.map_append,List.sum_append]
          change potential edit next.2+potential edit ts ≤ fuel
          omega
        change (next.1++(run edit fuel (next.2++ts)).1,(run edit fuel (next.2++ts)).2)=_
        rw [ih _ nextLive nextBudget]
        simp only [List.flatMap_cons,Prod.mk.injEq,List.flatMap_append,and_true]
        rw [decomp,List.append_assoc]
  · intro edit ts
    have live (rows : List Entry) (member : rows∈ts.flatMap (catalogs edit)) : keep rows=true := by
      obtain ⟨t,mt,entry⟩:=List.mem_flatMap.mp member
      exact (List.mem_filter.mp entry).2
    exact (byCatalogs edit ts).trans (Nat.mul_le_mul_left 2 (lengthFlat _ live))
