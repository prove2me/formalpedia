-- Prove2me | Definitions.hex_da.hex_15.Def_SscCarrylessAdd
-- name    : SscCarrylessAdd
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:53.838057+00:00
-- url     : https://prove2.me/theorems/da157685-3392-5c0e-9a34-5d68b7c1ae6e
-- title:
--   Carryless addition
-- statement:
--   A finite word program computes addition of unequal-length binary polynomials, including trailing coefficients.

import Definitions.hex_81.hex_ad.Def_SscBinaryPolynomials
import Definitions.hex_b1.hex_14.Def_SscCountedFold
import Definitions.hex_b3.hex_fc.Def_SscBinaryWord

namespace Ssc.D1.CarrylessAdd

open WordCode WordCode.Block WordCode.Resources BinaryPolynomial

def digit : Block 5 := WordArithmetic.select 0 (fun a=>WordArithmetic.select 1 (fun b=>push 2 (a ^^ b)))
def column : Block 5 := seq digit (seq (Block.tail 0) (Block.tail 1))
def columns : Block 5 := times 3 column
def setup : Block 5 := seq (assign 3 0) (clear 2)
def finish : Block 5 := seq (moveRev 2 1) (assign 2 1)
def program : Block 5 := seq setup (seq columns finish)

theorem columnRun (s : Store 5) :
    let t := column.proc.result s
    t 0=(s 0).tail ∧ t 1=(s 1).tail ∧ t 2=((s 0).headD false ^^ (s 1).headD false)::s 2 ∧ t 3=s 3 := by
  simp only [column,digit,seq,Proc.seq_result,CountedFold.selectHead]
  simp (disch := decide) [Block.tail,push,Function.update_of_ne]

theorem polynomial : Poly program := by
  have col : Poly column := poly_seq (WordArithmetic.selectPoly _ _ (fun _=>WordArithmetic.selectPoly _ _ (fun _=>push_poly _ _)))
    (poly_seq (tail_poly _) (tail_poly _))
  have g : Growth column 1 := growth_seq (WordArithmetic.selectGrowth _ _ (fun _=>WordArithmetic.selectGrowth _ _ (fun _=>push_growth _ _)))
    (growth_seq (tail_stable _) (tail_stable _))
  exact poly_seq (poly_seq (assign_poly _ _) (clear_poly _)) (poly_seq (times_poly 3 column (by decide) col g)
    (poly_seq (move_poly _ _ _) (assign_poly _ _)))

structure Scan (want xs : List Bool) (t : Store 5) : Prop where
  input : t 0=xs
  count : t 3=xs
  sum : (t 2).reverse++add xs (t 1)=want

private theorem next (want : List Bool) (b : Bool) (xs : List Bool) (s : Store 5) (h : Scan want (b::xs) s) :
    Scan want xs (column.proc.result (Function.update s 3 (s 3).tail)) := by
  let a := Function.update s (3:Fin 5) (s 3).tail
  have a0 : a 0=b::xs := (Function.update_of_ne (by decide : (0:Fin 5)≠3) ..).trans h.input
  have a1 : a 1=s 1 := Function.update_of_ne (by decide) ..
  have a2 : a 2=s 2 := Function.update_of_ne (by decide) ..
  have a3 : a 3=xs := by simp [a,h.count]
  obtain ⟨x,y,re,ct⟩ := columnRun a
  refine ⟨by simpa only [a0,List.tail_cons] using x,ct.trans a3,?_⟩
  rw [re,y,a0,a1,a2,List.headD_cons,List.reverse_cons,List.append_assoc]
  exact h.sum

theorem run (s : Store 5) : let t := program.proc.result s
    t 0=[] ∧ t 1=add (s 0) (s 1) ∧ t 2=add (s 0) (s 1) ∧ t 3=[] ∧ t 4=s 4 := by
  let a := setup.proc.result s
  let out := add (s 0) (s 1)
  have start : Scan out (s 0) a := by
    constructor <;> simp (disch := decide) [a,setup,seq,assign,clear,out,Function.update_of_ne]
  have end_ := CountedFold.run 3 column (by decide) (Scan out) (s 0) a start
    (fun _ _ h=>congrArg List.length h.count) (next out)
  let t := columns.proc.result a
  have c : t 0=[] := end_.input
  have n : t 3=[] := end_.count
  have sum : (t 2).reverse++t 1=out := end_.sum
  change finish.proc.result t 0=[] ∧ finish.proc.result t 1=out ∧ finish.proc.result t 2=out ∧ finish.proc.result t 3=[] ∧ _
  refine ⟨(finish.frame 0 (by decide) t).trans c,?_,?_,(finish.frame 3 (by decide) t).trans n,program.frame 4 (by decide) s⟩ <;>
    simpa (disch := decide) [finish,seq,moveRev,transfer,assign,Function.update_of_ne] using sum

theorem stable : Stable program := by
  intro n s _ fits i
  obtain ⟨a,b,c,d,e⟩ := run s
  have len : (add (s 0) (s 1)).length≤n := (BinaryPolynomial.length ..).le.trans (max_le (fits 0) (fits 1))
  fin_cases i <;> simp [a,b,c,d,e,len,fits 4]

def primitive : BinaryWord.Primitive := ⟨program,add,polynomial,fun s=>(run s).2.2.1⟩

end Ssc.D1.CarrylessAdd


