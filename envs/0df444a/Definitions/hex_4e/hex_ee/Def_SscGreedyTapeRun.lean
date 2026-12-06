-- Prove2me | Definitions.hex_4e.hex_ee.Def_SscGreedyTapeRun
-- name    : SscGreedyTapeRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:27.630429+00:00
-- url     : https://prove2.me/theorems/4eee4e23-52e2-5945-b127-d47ada3af2c0
-- title:
--   Output of a complete vertex sweep
-- statement:
--   Identifies both the resulting edge table and the emitted vertex labels after a sweep of either side.

import Definitions.hex_bc.hex_8d.Def_SscGreedyTape
import Definitions.hex_10.hex_15.Def_SscWordProcedureInit

namespace Ssc.D1.GreedyTape

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingEdit PackingChoice GreedyWords

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem walk {l r e k v} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (tag : Fin v→Fin l⊕Fin r) (side : Bool)
    (position : ∀i,placeWord [side] (List.replicate i.val true)=site (tag i))
    (vs : List (Fin v)) (index : ℕ) (order : vs.map Fin.val=List.range' index vs.length)
    (m : Marks l r k) (fuel : List Bool) (s : Store 12) (len : fuel.length=vs.length)
    (raw : s 0=graph ends m) (flag : s 2=[side]) (idx : s 3=List.replicate index true)
    (room : ∀n : Marks l r k,(graph ends n).length≤(s 5).length)
    (remaining : (s 4).length+vs.length*(2*k+1)≤(s 5).length) :
    let out := iterate 1 step.eval fuel s
    let run := sweep hk ends (vs.map tag) m
    out 0=graph ends run.1 ∧ out 4=s 4++run.2.flatMap label := by
  induction vs generalizing index m fuel s with
  | nil =>
    have zero : fuel=[] := List.length_eq_zero_iff.mp len
    simpa [zero,iterate,sweep] using raw
  | cons v vs ih =>
    cases fuel with
    | nil => simp at len
    | cons b bs =>
      simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at order
      have input : bs.length=vs.length := by simpa using len
      let a := Function.update s (1:Fin 12) bs
      let t := step.eval a
      let vertex := tag v
      let c := choose hk ends m vertex
      let n := changed m c vertex
      have atVertex : placeWord (a 2) (a 3)=site vertex := by
        change placeWord (s 2) (s 3)=_; rw [flag,idx,←order.1]; exact position v
      have digit : choice (a 0) (placeWord (a 2) (a 3))=List.replicate c.val true := by
        change choice (s 0) _=_; rw [raw,atVertex]; exact chosen hk ends m vertex
      have updated_ : PackingTable.updated (a 0) (actionWord (placeWord (a 2) (a 3)) (choice (a 0) (placeWord (a 2) (a 3))))=graph ends n := by
        rw [digit,atVertex]; change PackingTable.updated (s 0) _=_; rw [raw]; exact stored ends m vertex c
      have cells := advanced a
      have graph_ : t 0=graph ends n := by
        have h := congrFun cells 0
        change t 0=(PackingTable.updated (a 0) _).take (s 5).length at h
        rw [h,updated_,List.take_of_length_le (room n)]
      have room' := remaining
      rw [List.length_cons,Nat.succ_mul] at room'
      have nextLabel := labelSize c
      have ok : (s 4++label c).length≤(s 5).length := by simp only [List.length_append]; omega
      have labels : t 4=s 4++label c := by
        have h := congrFun cells 4
        change t 4=(s 4++framed (choice (a 0) (placeWord (a 2) (a 3))) []).take (s 5).length at h
        rw [h,digit]; exact List.take_of_length_le ok
      have same : t 5=s 5 := congrFun cells 5
      have index' : t 3=List.replicate (index+1) true := by
        have h : t 3=true::s 3 := congrFun cells 3
        rw [h,idx,List.replicate_succ]
      have next := ih (index+1) order.2 n bs t input graph_ ((show t 2=s 2 from congrFun cells 2).trans flag) index'
        (fun m=>by rw [same]; exact room m) (by rw [same,labels,List.length_append]; omega)
      dsimp only at next ⊢
      exact ⟨next.1,next.2.trans (by rw [labels]; simp only [List.map_cons,sweep,List.flatMap_cons,List.append_assoc]; rfl)⟩

theorem result {l r e k v} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (m : Marks l r k) (tag : Fin v→Fin l⊕Fin r) (side : Bool)
    (position : ∀i,placeWord [side] (List.replicate i.val true)=site (tag i))
    (s : Store 12) (raw : s 0=graph ends m) (clock : (s 1).length=v) (flag : s 2=[side]) :
    let run := sweep hk ends ((List.finRange v).map tag) m
    let out := program.eval s
    out 0=graph ends run.1 ∧ out 4=run.2.flatMap label := by
  let a := setup.eval s
  have h := prepared s
  have same0 : a 0=graph ends m := (congrFun h 0).trans raw
  have len : (a 1).length=(List.finRange v).length := (congrArg List.length (congrFun h 1)).trans (by simpa using clock)
  have size : a 5=capacity (graph ends m) (s 1) (s 2) := (congrFun h 5).trans (by rw [raw]; rfl)
  have room := initialRoom ends m (s 1) (s 2)
  have more := walk hk ends tag side position (List.finRange v) 0 (by simp [←List.range_eq_range']) m (a 1) a len same0
    ((congrFun h 2).trans flag) (congrFun h 3) (fun n=>by rw [size]; exact room.1 n)
    (by rw [show a 4=[] from congrFun h 4,size]; simpa only [List.length_nil,Nat.zero_add,List.length_finRange,←clock] using room.2)
  exact ⟨more.1,more.2.trans (by rw [show a 4=[] from congrFun h 4,List.nil_append])⟩

def bothCode := program.thenDo (sequence [call (packOp.place (Fin.castAddEmb 74)) 6 ![0],appendTo 6 4])
def both := exportWord (n:=3) (t:=9) bothCode 6

theorem bothValue {l r e k v} (hk : 0<k) (ends : Fin e→Fin l×Fin r) (m : Marks l r k) (tag : Fin v→Fin l⊕Fin r) (side : Bool)
    (position : ∀i,placeWord [side] (List.replicate i.val true)=site (tag i)) (clock : List Bool) (len : clock.length=v) :
    let run := sweep hk ends ((List.finRange v).map tag) m
    both.eval ![graph ends m,clock,[side]]=framed (graph ends run.1) (run.2.flatMap label) := by
  let s := initial 9 (![graph ends m,clock,[side]] : Store 3)
  have h := result hk ends m tag side position s rfl len rfl
  change bothCode.eval s 6=_
  simp (disch := decide) [bothCode,Operation.place,packOp,operation,Function.update_of_ne,h.1,h.2,framed,List.append_assoc]

def marked := exportWord (n:=3) (t:=9) program 0
def colors := exportWord (n:=3) (t:=9) program 4

end Ssc.D1.GreedyTape


