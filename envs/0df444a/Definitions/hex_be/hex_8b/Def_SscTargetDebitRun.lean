-- Prove2me | Definitions.hex_be.hex_8b.Def_SscTargetDebitRun
-- name    : SscTargetDebitRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:59.881629+00:00
-- url     : https://prove2.me/theorems/be8b0caa-b9cf-57d4-a0c5-fa4dca4cba45
-- title:
--   Exact exponent update
-- statement:
--   The program returns the complete updated exponent vector and a success bit.

import Definitions.hex_66.hex_5c.Def_SscTargetDebit
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec

namespace Ssc.WordCode.TargetDebit

open Block Resources

private theorem loopRun (xs : List Bool) (q : Cursor) (s : Store 6) (count : s 4=xs) (input : s 0=xs)
    (state : Holds s q) :
    let t := loop.proc.result s
    Holds t (scan xs q).2 ∧ t 0=[] ∧ t 4=[] ∧ t 2=(scan xs q).1.reverse++s 2 := by
  have safe : (4:Fin 6)∉body.writes := by decide
  induction xs generalizing s q with
  | nil =>
    have e := (Proc.repeat_empty 4 body.proc (body.frame 4 safe) s count).1
    change loop.proc.result s=s at e
    simp [e,scan,state,input,count]
  | cons b xs ih =>
    let a := Function.update s (4:Fin 6) xs
    let t := body.proc.result a
    have rep := (Proc.repeat_step 4 body.proc (body.frame 4 safe) s b xs count).1
    change loop.proc.result s=loop.proc.result t at rep
    have keep (j : Fin 6) (ne : j≠4) : a j=s j := Function.update_of_ne ne .. 
    have st : Holds a q := by simpa (disch := decide) [a,Holds,Function.update_of_ne] using state
    obtain ⟨st',src,rev⟩ := bodyRun a q b xs ((keep 0 (by decide)).trans input) st
    have cnt : t 4=xs := (body.frame 4 safe a).trans (Function.update_self ..)
    obtain ⟨last,done_,empty,acc⟩ := ih (action q b).2 t cnt src st'
    change t 2=(action q b).1.reverse++a 2 at rev
    rw [rep]
    exact ⟨last,done_,empty,by simpa only [scan,List.reverse_append,List.append_assoc,rev,keep 2 (by decide)] using acc⟩

theorem initRun (s : Store 6) :
    let a := init.proc.result s
    Holds a (start (s 1).length) ∧ a 0=s 0 ∧ a 2=[] ∧ a 4=s 0 := by
  cases h : s 1 with
  | nil => simp (disch := decide) [init,seq,assign,clear,branch,Proc.choose,idle,storeBit,push,h,start,Holds,Cursor.good,Cursor.active,
      Cursor.index,Function.update_of_ne]
  | cons b bs => cases b <;> simp (disch := decide) [init,seq,assign,clear,branch,Proc.choose,enable,storeBit,Block.tail,push,h,start,Holds,Cursor.good,
      Cursor.active,Cursor.index,Function.update_of_ne]

theorem run (s : Store 6) :
    let v := scan (s 0) (start (s 1).length)
    let t := program.proc.result s
    t 0=v.1 ∧ t 3=[v.2.good] ∧ t 1=[] ∧ t 2=[] ∧ t 4=[] ∧ t 5=[] := by
  let a := init.proc.result s
  let b := loop.proc.result a
  let v := scan (s 0) (start (s 1).length)
  obtain ⟨st,src,clear_,cnt⟩ := initRun s
  obtain ⟨st',nil_,c,rev⟩ := loopRun (s 0) (start (s 1).length) a cnt src st
  change b 0=[] at nil_
  change b 4=[] at c
  change b 2=v.1.reverse++a 2 at rev
  have empty : a 2=[] := clear_
  have good : b 3=[v.2.good] := st'.2.1
  change let t := finish.proc.result b; t 0=v.1 ∧ t 3=[v.2.good] ∧ t 1=[] ∧ t 2=[] ∧ t 4=[] ∧ t 5=[]
  simp (disch := decide) [finish,seq,moveRev,transfer,clear,Function.update_of_ne,nil_,c,rev,empty,good]

theorem stable : Stable program := by
  intro n s hn fit i
  obtain ⟨src,ok,a,b,c,d⟩ := run s
  fin_cases i
  · change (program.proc.result s 0).length≤n+0; rw [src]; exact (scanSize _ _).trans (fit 0)
  · simp [a]
  · simp [b]
  · change (program.proc.result s 3).length≤n+0; rw [ok]; simp; omega
  · simp [c]
  · simp [d]

def encoding (xs : List ℕ) := xs.flatMap D1.TapeCodec.natural.write

def lower : List ℕ→ℕ→List ℕ×Bool
  | [],_ => ([],false)
  | n::xs,0 => ((n-1)::xs,decide (0<n))
  | n::xs,j+1 => let t := lower xs j; (n::t.1,t.2)

theorem skipField (n j : ℕ) (xs : List Bool) :
    scan (D1.TapeCodec.natural.write n++xs) (.waiting (j+1))=
    (D1.TapeCodec.natural.write n++(scan xs (.waiting j)).1,(scan xs (.waiting j)).2) := by
  induction n with
  | zero => simp [D1.TapeCodec.natural,scan,action]
  | succ n ih =>
    have rw_ : D1.TapeCodec.natural.write (n+1)=true::D1.TapeCodec.natural.write n := by
      simp [D1.TapeCodec.natural,List.replicate_succ]
    simp only [rw_,List.cons_append,scan,action,if_true,List.nil_append,ih]

@[simp] theorem encodeCons (n : ℕ) (xs : List ℕ) :
    encoding (n::xs)=D1.TapeCodec.natural.write n++encoding xs := rfl

theorem counted (xs : List ℕ) (i : ℕ) :
    (scan (encoding xs) (.waiting i)).1=encoding (lower xs i).1 ∧ 
    (scan (encoding xs) (.waiting i)).2.good=(lower xs i).2 := by
  induction xs generalizing i with
  | nil => simp [encoding,scan,lower,Cursor.good]
  | cons n xs ih =>
    cases i with
    | zero =>
      cases n with
      | zero => simp [lower,encodeCons,D1.TapeCodec.natural,scan,action,doneScan,Cursor.good]
      | succ n => simp [lower,encodeCons,D1.TapeCodec.natural,List.replicate_succ,scan,action,doneScan,Cursor.good]
    | succ i =>
      have ⟨result,good⟩ := ih i
      simp only [lower,encodeCons,skipField,result,good,and_self]

end Ssc.WordCode.TargetDebit


