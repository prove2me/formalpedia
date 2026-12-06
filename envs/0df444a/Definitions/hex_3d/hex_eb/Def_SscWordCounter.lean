-- Prove2me | Definitions.hex_3d.hex_eb.Def_SscWordCounter
-- name    : SscWordCounter
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:51.821015+00:00
-- url     : https://prove2.me/theorems/3deb22ea-6d39-5836-b617-4015cf478881
-- title:
--   Reusable fixed-width binary counter
-- statement:
--   A fixed four-register routine increments a little-endian word in place and returns an empty guard exactly on overflow.

import Definitions.hex_81.hex_2f.Def_SscWordArithmeticBounds
import Definitions.hex_69.hex_63.Def_SscTensor

namespace Ssc.WordCode.WordCounter

open Block Resources

/-- The sum word and the carry out of a fixed-width binary increment. -/
def scan (c : Bool) : List Bool → List Bool × Bool
  | [] => ([],c)
  | b::xs =>
    let rest := scan (b && c) xs
    ((b ^^ c)::rest.1,rest.2)

theorem width (c : Bool) (xs : List Bool) : (scan c xs).1.length=xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons b xs ih => simp [scan,ih]

theorem value (c : Bool) (xs : List Bool) :
    bitsValue (scan c xs).1+2^xs.length*(if (scan c xs).2 then 1 else 0)=bitsValue xs+(if c then 1 else 0) := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons b xs ih =>
    have step := ih (b && c)
    cases b <;> cases c <;> simp only [scan,List.length_cons,pow_succ] <;>
      simp [bitsValue] at step ⊢ <;> split at step <;> simp_all <;> omega

theorem below (xs : List Bool) : bitsValue xs<2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => cases b <;> simp [bitsValue,pow_succ] at * <;> omega

theorem zeroValue (n : ℕ) : bitsValue (List.replicate n false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change 0+2*bitsValue (List.replicate n false)=0; simp [ih]

def column : Block 4 := seq (WordArithmetic.select 1 (fun b=>WordArithmetic.select 3
  (fun c=>seq (push 2 (b ^^ c)) (storeBit 3 (b && c))))) (Block.tail 1)

theorem safe : (0:Fin 4)∉column.writes := by decide

def columns : Block 4 := times 0 column safe

def finish : Block 4 := seq (moveRev 2 0) (WordArithmetic.select 3 (fun c=>if c then clear 3 else storeBit 3 true))

/-- Port zero is the little-endian counter. Port three is empty precisely on overflow. -/
def program : Block 4 := series [assign 1 0,clear 2,storeBit 3 true,columns,finish]

theorem polynomial : Poly program := by
  have one : Poly column := poly_seq (WordArithmetic.selectPoly _ _ (fun _=>WordArithmetic.selectPoly _ _
    (fun _=>poly_seq (push_poly _ _) (bit_poly _ _)))) (tail_poly _)
  have room : Growth column 1 := growth_seq (WordArithmetic.selectGrowth _ _ (fun _=>WordArithmetic.selectGrowth _ _
    (fun _=>growth_seq (push_growth _ _) (bit_stable _ _)))) (tail_stable _)
  have end_ : Poly finish := poly_seq (move_poly _ _ _) (WordArithmetic.selectPoly _ _ (fun c=>by
    cases c <;> first | exact clear_poly 3 | exact bit_poly 3 true))
  exact poly_seq (assign_poly _ _) (poly_seq (clear_poly _) (poly_seq (bit_poly _ _)
    (poly_seq (times_poly _ _ safe one room) (poly_seq end_ poly_skip))))

private theorem digit (s : Store 4) (b c : Bool) (xs : List Bool) (x : s 1=b::xs) (flag : s 3=[c]) :
    let t := column.proc.result s
    t 0=s 0 ∧ t 1=xs ∧ t 2=(b ^^ c)::s 2 ∧ t 3=[b && c] := by
  dsimp only
  simp only [column,seq,Proc.seq_result,WordArithmetic.selectRun _ _ _ b xs x,WordArithmetic.selectRun _ _ _ c [] flag]
  simp (disch := decide) [seq,Block.tail,push,storeBit,clear,Function.update_of_ne,x]

private theorem digits (xs : List Bool) (c : Bool) (s : Store 4)
    (control : s 0=xs) (input : s 1=xs) (flag : s 3=[c]) :
    let t := columns.proc.result s
    t 0=[] ∧ t 1=[] ∧ t 2=(scan c xs).1.reverse++s 2 ∧ t 3=[(scan c xs).2] := by
  dsimp only
  induction xs generalizing c s with
  | nil =>
    have e := (Proc.repeat_empty 0 column.proc (column.frame 0 safe) s control).1
    change columns.proc.result s=s at e
    simp [e,control,input,flag,scan]
  | cons x xs ih =>
    let a := Function.update s (0:Fin 4) xs
    let t := column.proc.result a
    have step := (Proc.repeat_step 0 column.proc (column.frame 0 safe) s x xs control).1
    change columns.proc.result s=columns.proc.result t at step
    obtain ⟨ct,ix,rx,fx⟩ := digit a x c xs
      (by simpa (disch := decide) [a,Function.update_of_ne] using input)
      (by simpa (disch := decide) [a,Function.update_of_ne] using flag)
    have cnt : t 0=xs := ct.trans (Function.update_self ..)
    obtain ⟨ec,es,rev,last⟩ := ih (x && c) t cnt ix fx
    have head : t 2=(x ^^ c)::s 2 := rx.trans (by simp (disch := decide) [a,Function.update_of_ne])
    rw [step]
    exact ⟨ec,es,by simpa [scan,head,List.append_assoc] using rev,last⟩

def gate (c : Bool) : List Bool := if c then [] else [true]

theorem run (s : Store 4) :
    let ans := scan true (s 0)
    let t := program.proc.result s
    t 0=ans.1 ∧ t 1=[] ∧ t 2=[] ∧ t 3=gate ans.2 := by
  dsimp only
  let a := (storeBit (3:Fin 4) true).proc.result ((clear 2).proc.result ((assign 1 0).proc.result s))
  have ac : a 0=s 0 := by simp (disch := decide) [a,assign,clear,storeBit,seq,push,Function.update_of_ne]
  have ax : a 1=s 0 := by simp (disch := decide) [a,assign,clear,storeBit,seq,push,Function.update_of_ne]
  have af : a 3=[true] := by simp (disch := decide) [a,storeBit,seq,clear,push]
  have ar : a 2=[] := by simp (disch := decide) [a,storeBit,seq,clear,push,Function.update_of_ne]
  let t := columns.proc.result a
  obtain ⟨tc,ti,tr,tf⟩ := digits (s 0) true a ac ax af
  let z := (moveRev (2:Fin 4) 0).proc.result t
  have zi : z 1=[] := by simpa (disch := decide) [z,moveRev,transfer,Function.update_of_ne,t] using ti
  have zo : z 0=(scan true (s 0)).1 := by simp [z,moveRev,transfer,t,tc,tr,ar]
  have ze : z 2=[] := by simp (disch := decide) [z,moveRev,transfer,Function.update_of_ne]
  have zf : z 3=[(scan true (s 0)).2] := by simpa (disch := decide) [z,moveRev,transfer,Function.update_of_ne,t] using tf
  change _ ∧ _ ∧ _ ∧ _
  let last := WordArithmetic.select (3:Fin 4) (fun c=>if c then clear 3 else storeBit 3 true)
  change last.proc.result z 0=_ ∧ last.proc.result z 1=_ ∧ last.proc.result z 2=_ ∧ last.proc.result z 3=_
  have h := WordArithmetic.selectRun (3:Fin 4) (fun c=>if c then clear 3 else storeBit 3 true) z _ [] zf
  change last.proc.result z=_ at h
  rw [h]
  cases e : (scan true (s 0)).2 <;> simp (disch := decide) [gate,zi,zo,ze,storeBit,seq,clear,push,Function.update_of_ne]

theorem stable : Stable program := by
  intro n s hn fit i
  obtain ⟨a,b,c,d⟩ := run s
  fin_cases i
  · simpa [a,width] using fit 0
  · simp [b]
  · simp [c]
  · change (program.proc.result s 3).length≤n+0
    rw [d]; unfold gate; split <;> simp <;> omega

end Ssc.WordCode.WordCounter


