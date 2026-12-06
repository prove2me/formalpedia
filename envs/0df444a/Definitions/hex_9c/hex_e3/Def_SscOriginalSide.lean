-- Prove2me | Definitions.hex_9c.hex_e3.Def_SscOriginalSide
-- name    : SscOriginalSide
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:56.596941+00:00
-- url     : https://prove2.me/theorems/9ce3a079-3847-5f99-b2aa-5f26914040f1
-- title:
--   Streaming one side of the input graph
-- statement:
--   A bounded routine reads each vertex, emits the compact row with its original side and index, and advances the cursor.

import Definitions.hex_5d.hex_45.Def_SscOriginalRows

namespace Ssc.D1.OriginalSide

open WordCode WordCode.WordProcedure WordCode.Resources OriginalRows

set_option maxRecDepth 4096

def amount (raw count : List Bool) :=
  let size := false::false::false::(raw++count)
  BinaryWord.copies size size.length

theorem amountSize (raw count : List Bool) : (amount raw count).length=(raw.length+count.length+3)^2 := by
  let word := false::false::false::(raw++count)
  have repeated (x : List Bool) (n : ℕ) : (BinaryWord.copies x n).length=n*x.length := by
    induction n with
    | zero => simp [BinaryWord.copies]
    | succ n ih => rw [BinaryWord.copies_succ,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
  simp [amount,repeated,pow_two]

def setup : WordProcedure.Command 9 18 := sequence [
  copyTo 7 0,appendTo 7 1,pushAt 7 false,pushAt 7 false,pushAt 7 false,
  call ((binary BinaryWord.broadcast).place (Fin.castAddEmb 13)) 7 ![7,7],
  clearAt 3,clearAt 4,bitAt 5 false,appendTo 5 2,clearAt 6,bitAt 8 false]

theorem prepared (s : Store 9) :
    setup.eval s= ![s 0,s 1,s 2,[],[],false::s 2,[],amount (s 0) (s 1),[false]] := by
  funext j; fin_cases j <;>
    simp (disch := decide) [setup,Operation.place,binary,BinaryWord.broadcast,amount,Function.update_of_ne]

def portWord (x : List Bool) := OriginalPorts.data.eval ![x]
def skipWord (x : List Bool) := OriginalRows.skipRow.eval ![x]

private def readPorts := (unaryOp OriginalPorts.data).place (Fin.castAddEmb 3)
attribute [local irreducible] OriginalRows.skipRow OriginalPorts.data

def step : WordProcedure.Command 9 18 := sequence [
  call readPorts 6 ![0],appendTo 4 6,appendTo 4 5,appendTo 4 3,appendTo 4 8,
  call (unaryOp OriginalRows.skipRow) 0 ![0],pushAt 3 true]

theorem advanced (s : Store 9) :
    step.eval s= ![skipWord (s 0),s 1,s 2,true::s 3,s 4++portWord (s 0)++s 5++s 3++s 8,
      s 5,portWord (s 0),s 7,s 8] := by
  funext j; fin_cases j <;>
    simp (disch := decide) [step,readPorts,Operation.place,unaryOp,skipWord,portWord,Function.update_of_ne]

private theorem countSaved (s : Store 9) : step.eval s 1=s 1 := congrFun (advanced s) 1
private theorem sizeSaved (s : Store 9) : step.eval s 7=s 7 := congrFun (advanced s) 7

def consume := WordLimit.loop (by decide : 9≤18) 7 1 step countSaved sizeSaved
def program := setup.thenDo consume

def data := exportWord (n:=3) (t:=6) program 4
def remainder := exportWord (n:=3) (t:=6) program 0

end Ssc.D1.OriginalSide


