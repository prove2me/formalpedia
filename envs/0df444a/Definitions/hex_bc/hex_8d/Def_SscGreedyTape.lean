-- Prove2me | Definitions.hex_bc.hex_8d.Def_SscGreedyTape
-- name    : SscGreedyTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:06.857646+00:00
-- url     : https://prove2.me/theorems/bc8dfacb-20e1-5996-ad93-73acf8d65351
-- title:
--   A finite program for sequential vertex coloring
-- statement:
--   Implements the guarded loop that colors one vertex at a time using exact conditional expectations.

import Definitions.hex_ae.hex_a6.Def_SscGreedyWords

namespace Ssc.D1.GreedyTape

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingMachine PackingPair PackingEdit PackingTable PackingChoice

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def setup : Command 12 82 := sequence [
  copyTo 5 0,appendTo 5 1,appendTo 5 2,pushAt 5 true,pushAt 5 true,
  call (PackingScore.mul (by decide)) 5 ![5,5],appendTo 5 5,appendTo 5 5,appendTo 5 5,appendTo 5 5,
  clearAt 3,clearAt 4,clearAt 6,clearAt 7,clearAt 8,clearAt 9,clearAt 10,clearAt 11]

theorem prepared (s : Store 12) :
    setup.eval s= ![s 0,s 1,s 2,[],[],GreedyWords.capacity (s 0) (s 1) (s 2),[],[],[],[],[],[]] := by
  funext j; fin_cases j <;> simp (disch := decide) [setup,PackingScore.mul,Operation.place,binary,BinaryWord.broadcast,
    GreedyWords.capacity,Function.update_of_ne]

def placeWord (side idx : List Bool) := four side idx [] []
def step : Command 12 82 := sequence [
  clearAt 6,call (quad.place (Fin.castAddEmb 68)) 7 ![2,3,6,6],call PackingChoice.select 8 ![0,7],
  call (makeAction.place (Fin.castAddEmb 60)) 9 ![7,8],call (PackingTable.update.place (Fin.castAddEmb 26)) 0 ![0,9],
  call (packOp.place (Fin.castAddEmb 74)) 10 ![8],appendTo 4 10,
  call (WordLimit.takePrefix.place (Fin.castAddEmb 73)) 4 ![4,5],call (WordLimit.takePrefix.place (Fin.castAddEmb 73)) 0 ![0,5],
  pushAt 3 true,clearAt 7,clearAt 8,clearAt 9,clearAt 10,clearAt 11]

theorem advanced (s : Store 12) :
    let location := placeWord (s 2) (s 3)
    let c := choice (s 0) location
    let action := actionWord location c
    step.eval s= ![(updated (s 0) action).take (s 5).length,s 1,s 2,true::s 3,
      (s 4++framed c []).take (s 5).length,s 5,[],[],[],[],[],[]] := by
  funext j; fin_cases j <;> simp (disch := decide) [step,Operation.place,quad,select,makeAction,PackingTable.update,packOp,
    WordLimit.takePrefix,operation,placeWord,Function.update_of_ne]

def loop : Command 12 82 := counted 1 step (fun s=>congrFun (advanced s) 1) 1 (by
  intro B s big fit j
  rw [advanced]; fin_cases j
  · change (List.take (s 5).length _).length≤_; rw [List.length_take]; have := fit 5; omega
  · exact (fit 1).trans (by omega)
  · exact (fit 2).trans (by omega)
  · exact Nat.succ_le_succ (fit 3)
  · change (List.take (s 5).length _).length≤_; rw [List.length_take]; have := fit 5; omega
  · exact (fit 5).trans (by omega)
  all_goals exact Nat.zero_le _)

def program := setup.thenDo loop

end Ssc.D1.GreedyTape


