-- Prove2me | Definitions.hex_c2.hex_77.Def_SscUnaryArithmetic
-- name    : SscUnaryArithmetic
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:58.933171+00:00
-- url     : https://prove2.me/theorems/c2773a30-e666-5c06-bd8f-ebff0d6a388c
-- title:
--   Recursive leaf test
-- statement:
--   The programs compare word lengths, compute the integer square root and implement the exact D.1 split criterion.

import Definitions.hex_3b.hex_d0.Def_SscUnarySearch
import Definitions.hex_e4.hex_b7.Def_SscModeWidth
import Definitions.hex_d8.hex_0b.Def_SscParameters
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log

namespace Ssc.WordCode.UnaryArithmetic

open WordProcedure Resources Block UnarySearch

set_option maxRecDepth 4096

theorem sizeCopies (x : List Bool) (n : ℕ) : (BinaryWord.copies x n).length=n*x.length := by
  induction n with
  | zero => simp [BinaryWord.copies]
  | succ n ih => rw [BinaryWord.copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

def emptyBlock : Block 5 := branch 0 (storeBit 2 true) (storeBit 2 false) (storeBit 2 false)

def empty : Operation 5 1 where
  input := Fin.castAddEmb 4
  output := 2
  body := emptyBlock
  eval s := [(s 0).isEmpty]
  polynomial := branch_poly _ (bit_poly ..) (bit_poly ..) (bit_poly ..)
  correct s := by
    change emptyBlock.proc.result s 2=[(s 0).isEmpty]
    cases h : s 0 with
    | nil => simp [emptyBlock,branch,Proc.choose,h,storeBit,seq,clear,push]
    | cons b xs => cases b <;> simp [emptyBlock,branch,Proc.choose,h,storeBit,seq,clear,push]

def compareCode : WordProcedure.Command 3 5 := WordProcedure.sequence [call (binary BinaryWord.drop) 2 ![0,1],call empty 2 ![2]]

def atMost : Operation 8 2 := operation compareCode (Fin.castAddEmb 1) 2
  (fun s=>[decide ((s 0).length≤(s 1).length)]) (by
    intro s
    have eq : ((s 0).drop (s 1).length).isEmpty=decide ((s 0).length≤(s 1).length) := by
      apply Bool.eq_iff_iff.mpr
      simp [List.isEmpty_iff, List.drop_eq_nil_iff]
    simp (disch := decide) [compareCode,binary,BinaryWord.drop,empty,eq] <;> rfl)

def squareCode : WordProcedure.Command 4 8 := WordProcedure.sequence [
  call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 3)) 3 ![0,0],call atMost 3 ![3,1]]

def squareTest : Operation 12 3 := operation squareCode (Fin.castAddEmb 1) 3
  (fun s=>[decide ((s 0).length*(s 0).length≤(s 1).length)]) (by
    intro s
    simp (disch := decide) [squareCode,Operation.place,binary,BinaryWord.broadcast,atMost,operation,Function.update_of_ne,sizeCopies] <;> rfl)

theorem testSquare (x y : List Bool) (i : ℕ) :
    condition squareTest x y i=true ↔ i≤x.length.sqrt := by
  simp [condition,squareTest,operation,Nat.le_sqrt]

def squareRootCode : WordProcedure.Command 2 18 := call (lastIndex squareTest) 1 ![0,0,0]

def squareRoot : Operation 20 1 := operation squareRootCode (Fin.castAddEmb 1) 1
  (fun s=>List.replicate (s 0).length.sqrt true) (by
    intro s
    change List.replicate (scan (condition squareTest (s 0) (s 0)) (s 0).length 0 0) true=List.replicate (s 0).length.sqrt true
    have computed := threshold _ _ (testSquare (s 0) (s 0)) (s 0).length 0
    simpa only [Nat.zero_min,Nat.zero_add,min_eq_right (Nat.sqrt_le_self _)] using congrArg (fun n=>List.replicate n true) computed)

def logPlusOne : Operation 4 1 where
  input := Fin.castAddEmb 3
  output := 3
  body := ModeWidth.program
  eval s := List.replicate (Nat.clog 2 ((s 0).length+1)) false
  polynomial := ModeWidth.polynomial
  correct s := (ModeWidth.run s).2.2.2

/-- Test the D.1 split rule on the unary scale and current edge count. -/
def splitCode : WordProcedure.Command 5 20 := WordProcedure.sequence [
  copyTo 2 0,tailAt 2,call (logPlusOne.place (Fin.castAddEmb 16)) 2 ![2],call squareRoot 2 ![2],
  copyTo 3 1,tailAt 3,call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 15)) 3 ![2,3],
  call (atMost.place (Fin.castAddEmb 12)) 4 ![0,3]]

theorem splitValue (s : Store 5) (hs : 2≤(s 0).length) :
    splitCode.eval s 4=[decide (D1.leafThreshold (s 0).length (Nat.clog 2 (s 0).length)<(s 1).length)] := by
  let n := (s 0).length
  let k := (Nat.clog 2 n).sqrt
  have logPos : 0<Nat.clog 2 n := Nat.clog_pos (by decide) (by dsimp [n]; omega)
  have kp : 0<k := Nat.sqrt_pos.mpr logPos
  have adjust : (s 0).length-1+1=(s 0).length := by omega
  have test : (n≤((s 1).length-1)*k) ↔ D1.leafThreshold n (Nat.clog 2 n)<(s 1).length := by
    unfold D1.leafThreshold
    change _ ↔ n ⌈/⌉ k<(s 1).length
    cases e : (s 1).length with
    | zero => have hn : 0<n := by dsimp [n]; omega
              simp [Nat.not_le_of_gt hn]
    | succ m => rw [Nat.succ_sub_one,Nat.lt_succ_iff,ceilDiv_le_iff_le_mul kp,Nat.mul_comm]
  simp (disch := decide) [splitCode,Operation.place,binary,BinaryWord.broadcast,squareRoot,operation,atMost,
    logPlusOne,List.length_tail,adjust,sizeCopies,Function.update_of_ne]
  exact test

end Ssc.WordCode.UnaryArithmetic


