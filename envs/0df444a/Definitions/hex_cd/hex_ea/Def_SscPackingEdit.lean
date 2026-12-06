-- Prove2me | Definitions.hex_cd.hex_ea.Def_SscPackingEdit
-- name    : SscPackingEdit
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:12.331818+00:00
-- url     : https://prove2.me/theorems/cdeac5bf-6cd1-52ab-98af-9e79b1db1154
-- title:
--   Updating one color in an edge row
-- statement:
--   Updates the chosen side of one indexed edge when its endpoint is the selected vertex.

import Definitions.hex_cb.hex_3c.Def_SscPackingPair

namespace Ssc.D1.PackingEdit

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingMachine PackingPair

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def quadCode : Command 6 8 := sequence [
  call packOp 4 ![0],call packOp 5 ![1],appendTo 4 5,call packOp 5 ![2],appendTo 4 5,call packOp 5 ![3],appendTo 4 5]

def quad : Operation 14 4 := operation quadCode (Fin.castAddEmb 2) 4 (fun s=>four (s 0) (s 1) (s 2) (s 3)) (by
  intro s
  change quadCode.eval s 4=four (s 0) (s 1) (s 2) (s 3)
  simp (disch := decide) [quadCode,packOp,operation,Function.update_of_ne,four,framed,List.append_assoc])

def action (side : Bool) (vertex color : ℕ) := four [side] (List.replicate vertex true) (List.replicate (color+1) true) []

def applyWord (edge act : List Bool) :=
  let right := (PackingPair.index 0 act).headD false
  let l := PackingPair.index 0 edge
  let a := PackingPair.index 1 edge
  let r := PackingPair.index 2 edge
  let b := PackingPair.index 3 edge
  let label := PackingPair.index 2 act
  let endpoint := if right then r else l
  let hit := decide (endpoint.length=(PackingPair.index 1 act).length)
  four l (if right then a else if hit then label else a) r (if right then (if hit then label else b) else b)

def editCode : Command 14 15 := sequence [
  call (field 0) 2 ![0],call (field 1) 3 ![0],call (field 2) 4 ![0],call (field 3) 5 ![0],
  call (field 0) 6 ![1],call (field 1) 7 ![1],call (field 2) 8 ![1],
  call (chooseWord.place (Fin.castAddEmb 11)) 9 ![6,2,4],call (equalLength.place (Fin.castAddEmb 2)) 10 ![9,7],
  call (chooseWord.place (Fin.castAddEmb 11)) 11 ![10,3,8],call (chooseWord.place (Fin.castAddEmb 11)) 12 ![10,5,8],
  call (chooseWord.place (Fin.castAddEmb 11)) 3 ![6,11,3],call (chooseWord.place (Fin.castAddEmb 11)) 5 ![6,5,12],
  call (quad.place (Fin.castAddEmb 1)) 13 ![2,3,4,5]]

def edit : Operation 29 2 := operation editCode (Fin.castAddEmb 12) 13 (fun s=>applyWord (s 0) (s 1)) (by
  intro s
  change editCode.eval s 13=applyWord (s 0) (s 1)
  simp (disch := decide) [editCode,field,Operation.place,chooseWord,equalLength,quad,operation,Function.update_of_ne,applyWord])

theorem editLeft {l r e k} (ends : Fin e→Fin l×Fin r) (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) (v : Fin l) (c : Fin k) (i : Fin e) :
    applyWord (edge ends f g i) (action false v.val c.val)=edge ends (Function.update f v (some c)) g i := by
  have old := fields (List.replicate (ends i).1.val true) (mark (f (ends i).1)) (List.replicate (ends i).2.val true) (mark (g (ends i).2))
  have act := fields [false] (List.replicate v.val true) (List.replicate (c.val+1) true) []
  unfold applyWord edge action
  simp only [act.1,act.2.1,act.2.2.1,old.1,old.2.1,old.2.2.1,old.2.2.2,List.headD_cons,List.length_replicate,Bool.false_eq_true,if_false,decide_eq_true_eq]
  by_cases eq : (ends i).1=v
  · rw [eq]; simp [mark]
  · simp [Function.update_of_ne eq,show (ends i).1.val≠v.val from fun h=>eq (Fin.ext h)]

theorem editRight {l r e k} (ends : Fin e→Fin l×Fin r) (f : Fin l→Option (Fin k)) (g : Fin r→Option (Fin k)) (v : Fin r) (c : Fin k) (i : Fin e) :
    applyWord (edge ends f g i) (action true v.val c.val)=edge ends f (Function.update g v (some c)) i := by
  have old := fields (List.replicate (ends i).1.val true) (mark (f (ends i).1)) (List.replicate (ends i).2.val true) (mark (g (ends i).2))
  have act := fields [true] (List.replicate v.val true) (List.replicate (c.val+1) true) []
  unfold applyWord edge action
  simp only [act.1,act.2.1,act.2.2.1,old.1,old.2.1,old.2.2.1,old.2.2.2,List.headD_cons,List.length_replicate,if_true,decide_eq_true_eq]
  by_cases eq : (ends i).2=v
  · rw [eq]; simp [mark]
  · simp [Function.update_of_ne eq,show (ends i).2.val≠v.val from fun h=>eq (Fin.ext h)]

theorem indexBound (n : ℕ) (raw : List Bool) : (PackingPair.index n raw).length≤raw.length := by
  induction n generalizing raw with
  | zero => change (WordChunk.padded (PackedNat.split raw).1 _).length≤_; rw [WordChunk.length]; exact (PackedNat.size raw).1
  | succ n ih => exact (ih (rest raw)).trans (shrinks raw)

theorem framedLength (x tail : List Bool) : (framed x tail).length=2*x.length+1+tail.length := by simp [framed]; omega

theorem quadLength (a b c d : List Bool) : (four a b c d).length=2*(a.length+b.length+c.length+d.length)+4 := by
  simp only [four,framedLength,List.length_nil]; omega

theorem editSize (x act : List Bool) : (framed (applyWord x act) []).length≤16*(x.length+act.length)+9 := by
  rw [framedLength,List.length_nil,applyWord,quadLength]
  have a := indexBound 0 x
  have b := indexBound 1 x
  have c := indexBound 2 x
  have d := indexBound 3 x
  have e := indexBound 2 act
  split_ifs <;> omega

end Ssc.D1.PackingEdit


