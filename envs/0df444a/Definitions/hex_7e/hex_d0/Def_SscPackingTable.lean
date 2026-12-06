-- Prove2me | Definitions.hex_7e.hex_d0.Def_SscPackingTable
-- name    : SscPackingTable
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:52.316876+00:00
-- url     : https://prove2.me/theorems/7ed0676e-9d33-5a84-8a08-7f4bbf57ec1d
-- title:
--   Updating a serialized coloring
-- statement:
--   Changes the selected vertex color throughout the edge table, preserving the record framing and order.

import Definitions.hex_33.hex_9d.Def_SscPackingScoreProof
import Definitions.hex_cd.hex_ea.Def_SscPackingEdit
import Definitions.hex_b1.hex_8f.Def_SscIndexedMap

namespace Ssc.D1.PackingTable

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingEdit PackingScore

set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

def changed (i : ℕ) (x act : List Bool) := framed (applyWord (item x (List.replicate i true)) act) []
def entryCode : Command 5 29 := sequence [
  call (inputRest (by decide)) 3 ![1],call (inputRest (by decide)) 3 ![3],call (fetch (by decide)) 3 ![3,0],
  call edit 4 ![3,2],call (packOp.place (Fin.castAddEmb 21)) 4 ![4]]

def entry : Operation 34 3 := operation entryCode (Fin.castAddEmb 2) 4 (fun s=>framed (applyWord (item (s 1) (s 0)) (s 2)) []) (by
  intro s
  change entryCode.eval s 4=framed (applyWord (item (s 1) (s 0)) (s 2)) []
  simp (disch := decide) [entryCode,inputRest,restOp,fetch,WordRecords.get,Operation.place,edit,packOp,operation,
    item,table,PackingPair.index,Function.update_of_ne])

def capacity (x act : List Bool) :=
  let u := true::(x++act)
  let v := u++u
  let w := v++v
  let z := w++w
  z++z

theorem room (i : ℕ) (x act : List Bool) : (changed i x act).length≤(capacity x act).length := by
  have item_ : (item x (List.replicate i true)).length≤x.length := (indexBound _ _).trans ((shrinks (rest x)).trans (shrinks x))
  have cap := editSize (item x (List.replicate i true)) act
  change (framed (applyWord _ _) []).length≤_
  simp only [capacity,List.length_append,List.length_cons]
  omega

def rows (x act : List Bool) := (List.range (count x).length).flatMap (fun i=>changed i x act)
def updated (x act : List Bool) := env (colors x) (count x) (rows x act)

def setup : Command 7 49 := sequence [
  copyTo 3 0,appendTo 3 1,pushAt 3 true,appendTo 3 3,appendTo 3 3,appendTo 3 3,appendTo 3 3,
  call (inputHead (by decide)) 4 ![0],call (inputRest (by decide)) 5 ![0],call (inputHead (by decide)) 5 ![5]]

theorem setupValue (s : Store 7) : setup.eval s= ![s 0,s 1,s 2,capacity (s 0) (s 1),colors (s 0),count (s 0),s 6] := by
  funext i; fin_cases i <;> simp (disch := decide) [setup,inputHead,inputRest,Operation.place,headOp,restOp,operation,Function.update_of_ne,
    capacity,colors,count]

def mapper := IndexedMap.program (by decide : 9≤34) entry

private theorem mapped (x act : List Bool) : mapper.eval ![x,act,capacity x act,count x]=rows x act :=
  IndexedMap.ascending _ entry x act _ _ (fun i _=>room i x act)

private theorem asFour (s : Store 4) : s= ![s 0,s 1,s 2,s 3] := by funext j; fin_cases j <;> rfl

def explicitMap : Operation 49 4 where
  input := mapper.input
  output := mapper.output
  body := mapper.body
  eval s := mapper.eval ![s 0,s 1,s 2,s 3]
  polynomial := mapper.polynomial
  correct s := (mapper.correct s).trans (congrArg mapper.eval (asFour _))

attribute [local irreducible] mapper
def code : Command 7 49 := sequence [
  setup,call explicitMap 6 ![0,1,3,5],call (packOp.place (Fin.castAddEmb 41)) 4 ![4],
  call (packOp.place (Fin.castAddEmb 41)) 5 ![5],appendTo 4 5,appendTo 4 6]

def update : Operation 56 2 := operation code (Fin.castAddEmb 5) 4 (fun s=>updated (s 0) (s 1)) (by
  intro s
  change code.eval s 4=updated (s 0) (s 1)
  simp (disch := decide) [code,setupValue,explicitMap,Operation.place,packOp,operation,mapped,updated,env,framed,List.append_assoc,Function.update_of_ne])

theorem serial (xs : List (List Bool)) (tail : List Bool) :
    stream xs tail=xs.flatMap (fun x=>framed x [])++tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change framed x (stream xs tail)=_
    rw [ih]; simp [framed,List.append_assoc]

theorem written {e k} (old new_ : Fin e→List Bool) (act : List Bool)
    (change_ : ∀i,applyWord (old i) act=new_ i) :
    updated (programData (k:=k) old) act=programData (k:=k) new_ := by
  let x := programData (k:=k) old
  have p := parameters (k:=k) old
  have clock : (count x).length=e := (congrArg List.length p.2.1).trans List.length_replicate
  have vr : (List.finRange e).map Fin.val=List.range e := by simp
  have serialized : rows x act=stream (List.ofFn new_) [] := by
    rw [rows,clock,←vr,List.flatMap_map,serial,List.append_nil,List.ofFn_eq_map,List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    change framed (applyWord (item x (List.replicate j.val true)) act) []=framed (new_ j) []
    rw [itemValue old j,change_]
  change env (colors x) (count x) (rows x act)=_
  rw [p.1,p.2.1,serialized]; rfl

end Ssc.D1.PackingTable


