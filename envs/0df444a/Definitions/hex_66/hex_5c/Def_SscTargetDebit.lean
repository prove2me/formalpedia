-- Prove2me | Definitions.hex_66.hex_5c.Def_SscTargetDebit
-- name    : SscTargetDebit
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:41.606456+00:00
-- url     : https://prove2.me/theorems/665cbe84-c2ef-5a9e-8a5f-70be8e470ef7
-- title:
--   Decrement a mode exponent
-- statement:
--   A fixed word program debits one exponent in a unary vector.

import Definitions.hex_1f.hex_14.Def_SscParsingPrimitives

namespace Ssc.WordCode.TargetDebit

open Block Resources

/-- A unary target entry ends at its zero delimiter. The active digit selects the
zero-based slot to decrease. A finished cursor records whether the decrease succeeded. -/
inductive Cursor where
  | waiting (index : ℕ)
  | done (ok : Bool)
  deriving DecidableEq

def Cursor.index : Cursor→ℕ | .waiting n=>n | .done _=>0
def Cursor.active : Cursor→Bool | .waiting _=>true | .done _=>false
def Cursor.good : Cursor→Bool | .waiting _=>false | .done b=>b

def action : Cursor→Bool→List Bool×Cursor
  | .done ok,b => ([b],.done ok)
  | .waiting 0,true => ([],.done true)
  | .waiting 0,false => ([false],.done false)
  | .waiting (n+1),b => ([b],.waiting (if b then n+1 else n))

def scan : List Bool→Cursor→List Bool×Cursor
  | [],q => ([],q)
  | b::xs,q =>
    let (out,next) := action q b
    let (tail,last) := scan xs next
    (out++tail,last)

def start : ℕ→Cursor | 0=>.done true | n+1=>.waiting n

def found (b : Bool) : Block 6 := seq (storeBit 5 false) (seq (storeBit 3 b) (if b then skip else push 2 false))
def pass (b : Bool) : Block 6 := seq (if b then skip else Block.tail 1) (push 2 b)
def arm (b : Bool) (active : Bool) : Block 6 :=
  if active then branch 1 (found b) (pass b) (pass b) else push 2 b
def body : Block 6 := seq (WordArithmetic.select 0 (fun b=>WordArithmetic.select 5 (arm b))) (Block.tail 0)
def loop : Block 6 := times 4 body
def enable : Block 6 := seq (Block.tail 1) (seq (storeBit 3 false) (storeBit 5 true))
def idle : Block 6 := seq (storeBit 3 true) (storeBit 5 false)
def init : Block 6 := seq (assign 4 0) (seq (clear 2) (branch 1 idle enable enable))
def finish : Block 6 := seq (moveRev 2 0) (seq (clear 1) (clear 5))
def program : Block 6 := seq init (seq loop finish)

private theorem growOne {v} {P : Block v} (h : Stable P) : Growth P 1 := fun n s hn f=>fits_mono (h n s hn f) (by omega)

theorem polynomial : Poly program := by
  have q (b : Bool) : Poly (found b) := poly_seq (bit_poly _ _) (poly_seq (bit_poly _ _) (by cases b <;> first | exact push_poly _ _ | exact poly_skip))
  have p (b : Bool) : Poly (pass b) := poly_seq (by cases b <;> first | exact tail_poly _ | exact poly_skip) (push_poly _ _)
  have a (b f : Bool) : Poly (arm b f) := by
    cases f
    · exact push_poly _ _
    · exact branch_poly _ (q b) (p b) (p b)
  have step : Poly body := poly_seq (WordArithmetic.selectPoly _ _ (fun b=>WordArithmetic.selectPoly _ _ (a b))) (tail_poly (0:Fin 6))
  have qg (b : Bool) : Growth (found b) 1 := by
    have branchBound : Growth (if b then (skip : Block 6) else push 2 false) 1 := by
      cases b <;> first | exact push_growth _ _ | exact growOne stable_skip
    exact growth_seq (bit_stable 5 false) (growth_seq (bit_stable 3 b) branchBound)
  have pg (b : Bool) : Growth (pass b) 1 :=
    growth_seq (show Stable (if b then (skip : Block 6) else Block.tail 1) by cases b <;> first | exact tail_stable _ | exact stable_skip) (push_growth _ _)
  have ag (b f : Bool) : Growth (arm b f) 1 := by
    cases f
    · exact push_growth _ _
    · exact branch_growth _ (qg b) (pg b) (pg b)
  have bounded : Growth body 1 := growth_seq (WordArithmetic.selectGrowth _ _ (fun b=>WordArithmetic.selectGrowth _ _ (ag b))) (tail_stable _)
  have yes : Poly enable := poly_seq (tail_poly _) (poly_seq (bit_poly _ _) (bit_poly _ _))
  have ini : Poly init := poly_seq (assign_poly _ _) (poly_seq (clear_poly _) (branch_poly _ (poly_seq (bit_poly _ _) (bit_poly _ _)) yes yes))
  exact poly_seq ini (poly_seq (times_poly 4 body (by decide) step bounded)
    (poly_seq (move_poly _ _ _) (poly_seq (clear_poly _) (clear_poly _))))

theorem scanSize (xs : List Bool) (c : Cursor) : (scan xs c).1.length≤xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons b xs ih =>
    have one : (action c b).1.length≤1 := by cases c with
      | done => simp [action]
      | waiting n => cases n <;> cases b <;> simp [action]
    have smaller := ih (action c b).2
    change ((action c b).1++(scan xs (action c b).2).1).length≤_
    simp only [List.length_append,List.length_cons]; omega

theorem doneScan (xs : List Bool) (ok : Bool) : scan xs (.done ok)=(xs,.done ok) := by
  induction xs <;> simp_all [scan,action]

def Holds (s : Store 6) (q : Cursor) := (s 1).length=q.index ∧ s 3=[q.good] ∧ s 5=[q.active]

theorem bodyRun (s : Store 6) (q : Cursor) (b : Bool) (xs : List Bool) (raw : s 0=b::xs) (state : Holds s q) :
    let a := action q b
    let t := body.proc.result s
    Holds t a.2 ∧ t 0=xs ∧ t 2=a.1.reverse++s 2 := by
  obtain ⟨idx,ok,active⟩ := state
  dsimp only
  simp only [body,seq,Proc.seq_result,WordArithmetic.selectRun _ _ s b xs raw,WordArithmetic.selectRun _ _ s q.active [] active]
  cases q with
  | done valid =>
    cases b <;> simp (disch := decide) [Cursor.active,Cursor.index,Cursor.good,action,arm,push,Block.tail,Holds,
      Function.update_of_ne,idx,ok,active,raw] at *
  | waiting n =>
    cases n with
    | zero =>
      have empty : s 1=[] := List.length_eq_zero_iff.mp idx
      cases b <;> simp (disch := decide) [Cursor.active,Cursor.index,Cursor.good,action,arm,found,branch,Proc.choose,seq,storeBit,
        push,clear,skip,Block.tail,Holds,Function.update_of_ne,empty,raw]
    | succ n =>
      have ne : s 1≠[] := by intro nil_; change (s 1).length=n+1 at idx; simp [nil_] at idx
      obtain ⟨c,cs,eq⟩ := List.exists_cons_of_ne_nil ne
      have len : cs.length=n := by change (s 1).length=n+1 at idx; simpa [eq] using idx
      cases c <;> cases b <;> simp (disch := decide) [Cursor.active,Cursor.index,Cursor.good,action,arm,pass,branch,Proc.choose,seq,
        push,skip,Block.tail,Holds,Function.update_of_ne,eq,len,ok,active,raw]

end Ssc.WordCode.TargetDebit


