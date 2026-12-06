-- Prove2me | Definitions.hex_32.hex_6f.Def_SscPackingMachine
-- name    : SscPackingMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:22.895065+00:00
-- url     : https://prove2.me/theorems/326fc89d-9fe3-5870-9d79-81870c52cd3f
-- title:
--   Polynomial tests on endpoint colors
-- statement:
--   Compares encoded vertex indices and partial color labels and computes the scaled conditional collision contribution.

import Definitions.hex_c2.hex_77.Def_SscUnaryArithmetic
import Definitions.hex_29.hex_28.Def_SscPacking

namespace Ssc.D1.PackingMachine

open WordCode WordCode.WordProcedure WordCode.Resources WordCode.UnaryArithmetic

def chooseCode : Command 4 0 := branchOn 0 (copyTo 3 1) (copyTo 3 2)
def chooseWord : Operation 4 3 := operation chooseCode (Fin.castAddEmb 1) 3
  (fun s=>if (s 0).headD false then s 2 else s 1) (by
    intro s
    change chooseCode.eval s 3=if (s 0).headD false then s 2 else s 1
    simp only [chooseCode,branch_eval,copyTo_eval]; split <;> rfl)

def equalCode : Command 5 8 := sequence [
  call atMost 2 ![0,1],call atMost 3 ![1,0],bitAt 4 false,call (chooseWord.place (Fin.castAddEmb 4)) 4 ![2,4,3]]

def equalLength : Operation 13 2 := operation equalCode (Fin.castAddEmb 3) 4
  (fun s=>[decide ((s 0).length=(s 1).length)]) (by
    intro s
    change equalCode.eval s 4=[decide ((s 0).length=(s 1).length)]
    by_cases h : (s 0).length≤(s 1).length
    · by_cases k : (s 1).length≤(s 0).length
      · have e := le_antisymm h k
        simp (disch := decide) [equalCode,Operation.place,chooseWord,atMost,operation,Function.update_of_ne,e]
      · have ne : (s 0).length≠(s 1).length := by omega
        simp (disch := decide) [equalCode,Operation.place,chooseWord,atMost,operation,Function.update_of_ne,h,k,ne]
    · have ne : (s 0).length≠(s 1).length := by omega
      simp (disch := decide) [equalCode,Operation.place,chooseWord,atMost,operation,Function.update_of_ne,h,ne])

def emptyTest := empty.place (Fin.castAddEmb 8)
def mux := chooseWord.place (Fin.castAddEmb 9)

/-- Inputs are two endpoint indices, their partial label words, and the label-count word.
The empty label word is unassigned; a label c has unary length c+1. -/
def agreeCode : Command 9 13 := sequence [
  clearAt 6,bitAt 8 true,
  call equalLength 7 ![2,3],call mux 5 ![7,6,4],
  call emptyTest 7 ![3],call mux 5 ![7,5,8],
  call emptyTest 7 ![2],call mux 5 ![7,5,8],
  call equalLength 7 ![0,1],call mux 5 ![7,5,4]]

def weight (x y a b colors : List Bool) : List Bool :=
  if x.length=y.length then colors else
  if a.isEmpty then [true] else if b.isEmpty then [true] else
  if a.length=b.length then colors else []

def agree : Operation 22 5 := operation agreeCode (Fin.castAddEmb 4) 5
  (fun s=>weight (s 0) (s 1) (s 2) (s 3) (s 4)) (by
    intro s
    change agreeCode.eval s 5=weight (s 0) (s 1) (s 2) (s 3) (s 4)
    simp (disch := decide) [agreeCode,equalLength,operation,emptyTest,mux,empty,chooseWord,Operation.place,
      weight,Function.update_of_ne])

def mark {k} : Option (Fin k)→List Bool
  | none => []
  | some c => List.replicate (c.val+1) true

theorem agrees {n k} (f : Fin n→Option (Fin k)) (i j : Fin n) :
    (weight (List.replicate i.val true) (List.replicate j.val true) (mark (f i)) (mark (f j))
      (List.replicate k true)).length=agreeScore f i j := by
  by_cases eq : i=j
  · subst j; simp [weight,agreeScore]
  · have diff : i.val≠j.val := fun h=>eq (Fin.ext h)
    cases x : f i with
    | none => simp [weight,mark,x,agreeScore,eq,diff]
    | some a =>
      cases y : f j with
      | none => simp [weight,mark,x,y,agreeScore,eq,diff]
      | some b =>
        by_cases h : a=b
        · subst b; simp [weight,mark,x,y,agreeScore,eq,diff]
        · have d : a.val≠b.val := fun e=>h (Fin.ext e)
          simp [weight,mark,x,y,agreeScore,eq,diff,h,d]

end Ssc.D1.PackingMachine


