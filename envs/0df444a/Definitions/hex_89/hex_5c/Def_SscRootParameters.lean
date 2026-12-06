-- Prove2me | Definitions.hex_89.hex_5c.Def_SscRootParameters
-- name    : SscRootParameters
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:51.734919+00:00
-- url     : https://prove2.me/theorems/895c7c08-ad38-506d-89a5-45f606752dcc
-- title:
--   Initial contraction parameters
-- statement:
--   Prepare the compact root graph, the selected extension modulus, the precision words and the output row width from the original input.

import Definitions.hex_4c.hex_1f.Def_SscRootFrame
import Definitions.hex_ba.hex_7d.Def_SscModulusParameters

namespace Ssc.D1.RootParameters

open WordCode WordCode.WordProcedure WordCode.Resources

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def selected (C n : ℕ) := let e := extensionDegree C n
  ModulusSelection.selectWord (List.replicate e false) (List.replicate (2^e) true)

def modulus (C : ℕ) : Operation 66 1 := operation (ModulusParameters.choose C) (Fin.castAddEmb 5) 0
  (fun args=>selected C (args 0).length) (ModulusParameters.selected C)

private theorem frameFrom (I : Input) : RootFrame.frame.eval ![(encode I).flatMap symbolBits]=RootFrame.rootWord I :=
  RootFrame.generated (initial 11 (![(encode I).flatMap symbolBits] : Store 1)) I rfl

attribute [local irreducible] RootFrame.frame ModulusParameters.choose

def num := ExternalFields.valueOp.place (Fin.castAddEmb 63)
def rest := ExternalFields.restOp.place (Fin.castAddEmb 63)

def prepare (C : ℕ) : Command 8 66 := sequence [
  call ((unaryOp RootFrame.frame).place (Fin.castAddEmb 27)) 1 ![0],
  call num 7 ![0],call (modulus C) 2 ![7],call rest 6 ![0],call num 3 ![6],
  call rest 6 ![6],call num 4 ![6],call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 61)) 5 ![3,2]]

structure Values (C : ℕ) (I : Input) (s : Store 8) : Prop where
  source : s 0=(encode I).flatMap symbolBits
  frame : s 1=RootFrame.rootWord I
  modulus : s 2=selected C I.s
  precision : (s 3).length=I.prec
  order : (s 4).length=I.ell
  width : (s 5).length=(selected C I.s).length*I.prec

private theorem copiesLength (x : List Bool) (n : ℕ) : (BinaryWord.copies x n).length=n*x.length := by
  induction n with
  | zero => simp [BinaryWord.copies]
  | succ n ih => rw [BinaryWord.copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem values (C : ℕ) (I : Input) (s : Store 8) (input : s 0=(encode I).flatMap symbolBits) :
    Values C I ((prepare C).eval s) := by
  let after_ := UnaryReader.encoded I.left (UnaryReader.encoded I.right (UnaryReader.encoded I.edges
    (OriginalRows.stream (RootInput.leftRows I) (OriginalRows.stream (RootInput.rightRows I) []))))
  let k := UnaryReader.encoded I.ell after_
  let p := UnaryReader.encoded I.prec k
  have raw : (encode I).flatMap symbolBits=UnaryReader.encoded I.s p := RootInput.original I
  have read0 := ExternalFields.split I.s p
  have read1 := ExternalFields.split I.prec k
  have read2 := ExternalFields.split I.ell after_
  change ExternalFields.number p=_ ∧ ExternalFields.rest p=k at read1
  change ExternalFields.number k=_ ∧ ExternalFields.rest k=_ at read2
  constructor <;> simp (disch := decide) [prepare,num,rest,unaryOp,modulus,operation,Operation.place,ExternalFields.restOp,ExternalFields.valueOp,
    binary,BinaryWord.broadcast,Function.update_of_ne,input,raw,read0.1,read0.2,read1.1,read1.2,read2.1,copiesLength]
  rw [←raw]; exact frameFrom I

end Ssc.D1.RootParameters


