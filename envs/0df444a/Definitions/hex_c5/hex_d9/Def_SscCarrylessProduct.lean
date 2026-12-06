-- Prove2me | Definitions.hex_c5.hex_d9.Def_SscCarrylessProduct
-- name    : SscCarrylessProduct
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:13.290671+00:00
-- url     : https://prove2.me/theorems/c5d9c69f-7419-5ab1-8d8c-4c95fa7fe48c
-- title:
--   Carryless multiplication
-- statement:
--   A finite word program reads the multiplier in reverse and computes the carryless product in polynomial time.

import Definitions.hex_da.hex_15.Def_SscCarrylessAdd
import Definitions.hex_5b.hex_80.Def_SscWordSequence

namespace Ssc.D1.CarrylessProduct

open WordCode WordCode.Block WordCode.Resources WordSequence BinaryPolynomial

abbrev reg (i : Fin 4) := port 4 i

def mix : Instruction 4 := ⟨CarrylessAdd.primitive,2,1,2⟩
def addIf (b : Bool) : Block 9 := if b then WordSequence.step mix else skip
def column : Block 9 := series [push (reg 2) false,WordArithmetic.select (reg 0) addIf,Block.tail (reg 0)]
def columns : Block 9 := times (reg 3) column
def setup : Block 9 := series [clear (reg 3),moveRev (reg 0) (reg 3),assign (reg 0) (reg 3),clear (reg 2)]
def program : Block 9 := seq setup columns

private theorem mixStable : Stable (WordSequence.step mix) :=
  growth_seq (assign_stable _ _) (growth_seq (assign_stable _ _) (growth_seq
    (Allocation.growth _ CarrylessAdd.stable) (growth_seq (assign_stable _ _) stable_skip)))

theorem polynomial : Poly program := by
  have addPoly : Poly (WordSequence.step mix) :=
    poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) (poly_seq
      (Allocation.polynomial _ CarrylessAdd.polynomial) (poly_seq (assign_poly _ _) poly_skip)))
  have body : Poly column := poly_seq (push_poly _ _) (poly_seq
    (WordArithmetic.selectPoly _ _ (fun b=>by cases b <;> first | exact addPoly | exact poly_skip)) (poly_seq (tail_poly _) poly_skip))
  have bounded : Growth column 1 := growth_seq (push_growth _ _) (growth_seq
    (WordArithmetic.selectGrowth (reg 0) addIf (g:=0) (fun b=>by cases b <;> first | exact mixStable | exact stable_skip)) (growth_seq (tail_stable _) stable_skip))
  have head_ : Poly setup := poly_seq (clear_poly _) (poly_seq (move_poly _ _ _) (poly_seq (assign_poly _ _) (poly_seq (clear_poly _) poly_skip)))
  exact poly_seq head_ (times_poly _ _ (by decide) body bounded)

theorem digit (s : Store 9) (b : Bool) (xs : List Bool) (inp : s (reg 0)=b::xs) :
    let t := column.proc.result s
    t (reg 0)=xs ∧ t (reg 1)=s (reg 1) ∧ t (reg 2)=BinaryPolynomial.step (s (reg 1)) b (s (reg 2)) ∧ t (reg 3)=s (reg 3) := by
  let a := (push (reg 2) false).proc.result s
  have x : a (reg 0)=b::xs := ((push (reg 2) false).frame (reg 0) (by decide) s).trans inp
  have y : a (reg 1)=s (reg 1) := (push (reg 2) false).frame (reg 1) (by decide) s
  have z : a (reg 2)=false::s (reg 2) := by simp [a,push]
  let t := (addIf b).proc.result a
  have result : t (reg 2)=BinaryPolynomial.step (s (reg 1)) b (s (reg 2)) := by
    cases b with
    | false => exact z
    | true =>
      have v := congrFun (WordSequence.visible a mix) 2
      change t (reg 2)=Function.update (a ∘ port 4) (2:Fin 4) (add (a (reg 1)) (a (reg 2))) 2 at v
      simpa only [Function.update_self,y,z,BinaryPolynomial.step,if_true] using v
  have read_ : t (reg 0)=b::xs := ((addIf b).frame (reg 0) (by cases b <;> decide) a).trans x
  have h := WordArithmetic.selectRun (reg 0) addIf a b xs x
  have last : column.proc.result s=(Block.tail (reg 0)).proc.result t := by
    change (Block.tail (reg 0)).proc.result ((WordArithmetic.select (reg 0) addIf).proc.result a)=_
    rw [h]
  dsimp only
  refine ⟨?_,column.frame (reg 1) (by decide) s,?_,column.frame (reg 3) (by decide) s⟩
  · rw [last]; simp [Block.tail,read_]
  · rw [last]; exact ((Block.tail (reg 0)).frame (reg 2) (by decide) t).trans result

structure Scan (y answer xs : List Bool) (s : Store 9) : Prop where
  cursor : s (reg 0)=xs
  input : s (reg 1)=y
  count : s (reg 3)=xs
  acc : xs.foldl (fun t b=>BinaryPolynomial.step y b t) (s (reg 2))=answer

private theorem next (y want : List Bool) (b : Bool) (xs : List Bool) (s : Store 9) (h : Scan y want (b::xs) s) :
    Scan y want xs (column.proc.result (Function.update s (reg 3) (s (reg 3)).tail)) := by
  let a := Function.update s (reg 3) (s (reg 3)).tail
  have x : a (reg 0)=b::xs := (Function.update_of_ne (by decide) ..).trans h.cursor
  have y0 : a (reg 1)=y := (Function.update_of_ne (by decide) ..).trans h.input
  have z : a (reg 2)=s (reg 2) := Function.update_of_ne (by decide) ..
  have n : a (reg 3)=xs := by simp [a,h.count]
  obtain ⟨rem_,saved,out,ct⟩ := digit a b xs x
  refine ⟨rem_,saved.trans y0,ct.trans n,?_⟩
  rw [out,y0,z]; exact h.acc

theorem result (s : Store 9) :
    program.proc.result s (reg 2)=product (s (reg 0)) (s (reg 1)) := by
  let a := setup.proc.result s
  let x := s (reg 0)
  let y := s (reg 1)
  have start : Scan y (product x y) x.reverse a := by
    constructor <;> simp (disch := decide) [a,setup,series,seq,skip,moveRev,transfer,assign,clear,Function.update_of_ne,x,y,
      product,List.foldl_reverse,Function.flip_def]
  have end_ := CountedFold.run (reg 3) column (by decide) (Scan y (product x y)) x.reverse a start
    (fun _ _ h=>congrArg List.length h.count) (next y (product x y))
  exact end_.acc

end Ssc.D1.CarrylessProduct


