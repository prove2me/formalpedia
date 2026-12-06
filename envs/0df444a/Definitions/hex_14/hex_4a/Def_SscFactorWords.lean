-- Prove2me | Definitions.hex_14.hex_4a.Def_SscFactorWords
-- name    : SscFactorWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:59.95462+00:00
-- url     : https://prove2.me/theorems/144a32c0-722f-5c78-85c4-954253cab9f0
-- title:
--   Testing two monic factors
-- statement:
--   Multiply both proposed monic words, add the proposed product and test all result bits for zero.

import Definitions.hex_6b.hex_e7.Def_SscWordProcedureOps
import Definitions.hex_c5.hex_d9.Def_SscCarrylessProduct

namespace Ssc.D1.FactorWords

open WordCode WordCode.WordProcedure WordCode.Resources BinaryPolynomial

def zeroStep : Command 3 0 := (branchOn 0 idle (bitAt 2 false)).thenDo (tailAt 0)

private theorem zeroTail (s : Store 3) : zeroStep.eval s=Function.update
    (if (s 0).headD false then Function.update s 2 [false] else s) 0 (s 0).tail := by
  simp only [zeroStep,then_eval,tailAt_eval,branch_eval,bitAt_eval,idle_eval]
  cases h : (s 0).headD false <;> simp (disch := decide) [Function.update_of_ne]

private theorem keep (s : Store 3) : zeroStep.eval s 1=s 1 := by
  rw [zeroTail]; cases h : (s 0).headD false <;> simp (disch := decide) [Function.update_of_ne]

private theorem cap (n : ℕ) (s : Store 3) (big : 2≤n) (fits : Fits s n) : Fits (zeroStep.eval s) (n+0) := by
  rw [zeroTail,Nat.add_zero]; apply fits_update
  · cases h : (s 0).headD false <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact fits
    · exact fits_update fits _ _ (by simp; omega)
  · rw [List.length_tail]; have := fits 0; omega

def zero : Command 3 0 := sequence [copyTo 1 0,bitAt 2 true,counted 1 zeroStep keep 0 cap]

private theorem visited (xs : List Bool) (s : Store 3) (front : s 0=xs) :
    iterate 1 zeroStep.eval xs s 2=(if xs.any id then [false] else s 2) := by
  induction xs generalizing s with
  | nil => simp [iterate]
  | cons bit xs ih =>
    let a := Function.update s (1:Fin 3) xs
    let t := zeroStep.eval a
    have ax : a 0=bit::xs := (Function.update_of_ne (by decide) ..).trans front
    have tx : t 0=xs := by simp [t,zeroTail,ax]
    have flag : t 2=(if bit then [false] else s 2) := by
      cases bit <;> simp (disch := decide) [t,zeroTail,ax,a,front,Function.update_of_ne]
    change iterate 1 zeroStep.eval xs t 2=_
    rw [ih t tx,flag]
    cases bit <;> cases h : xs.any id <;> simp [h]

def zeroOp : Operation 3 1 := operation zero (Fin.castAddEmb 2) 2 (fun s=>[!((s 0).any id)]) (by
  intro s
  let a := (bitAt (w:=0) (2:Fin 3) true).eval ((copyTo (w:=0) (1:Fin 3) 0).eval s)
  have x : a 0=s 0 := by simp (disch := decide) [a,Function.update_of_ne]
  have ct : a 1=s 0 := by simp (disch := decide) [a,Function.update_of_ne]
  have flag : a 2=[true] := by simp [a]
  change iterate 1 zeroStep.eval (a 1) a 2=[!((s 0).any id)]
  rw [ct,visited (s 0) a x,flag]
  cases (s 0).any id <;> rfl)

def multiply : Operation 9 2 where
  input := (Fin.castAddEmb 2).trans (WordSequence.port 4)
  output := CarrylessProduct.reg 2
  body := CarrylessProduct.program
  eval s := product (s 0) (s 1)
  polynomial := CarrylessProduct.polynomial
  correct := CarrylessProduct.result

def plus : Operation 9 2 := (binary CarrylessAdd.primitive).place (Fin.castAddEmb 4)
def isZero : Operation 9 1 := zeroOp.place (Fin.castAddEmb 6)

def check : Command 4 9 := sequence [
  bitAt 3 true,appendTo 0 3,appendTo 1 3,appendTo 2 3,
  call multiply 0 ![0,1],call plus 0 ![0,2],call isZero 0 ![0]]

def factor : Operation 13 3 := operation check (Fin.castAddEmb 1) 0
  (fun s=>[testProduct (s 0) (s 1) (s 2)]) (by
    intro s
    simp (disch := decide) [check,multiply,plus,isZero,zeroOp,operation,binary,Operation.place,CarrylessAdd.primitive,testProduct,
      Function.comp_def,Function.update_of_ne] <;> rfl)

end Ssc.D1.FactorWords


