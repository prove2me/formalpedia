-- Prove2me | Definitions.hex_a8.hex_69.Def_SscRankMachine
-- name    : SscRankMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:55.072467+00:00
-- url     : https://prove2.me/theorems/a8698527-3b4d-5d12-8a08-2496334cfafc
-- title:
--   Counting preceding edges of the same color
-- statement:
--   A polynomial finite-stack routine computes the rank of an edge by scanning the fully marked endpoint table.

import Definitions.hex_83.hex_c3.Def_SscClassRank
import Definitions.hex_33.hex_9d.Def_SscPackingScoreProof

namespace Ssc.D1.RankMachine

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingMachine PackingPair PackingScore IndexedFold

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def fieldAt {w} (h : 15≤w) (n : ℕ) := (field n).place (Fin.castLEEmb h)

def sameCode : Command 9 15 := sequence [
  call (fieldAt (by decide) 1) 3 ![0],call (fieldAt (by decide) 1) 4 ![1],
  call (equalLength.place (Fin.castAddEmb 2)) 5 ![3,4],
  call (fieldAt (by decide) 3) 3 ![0],call (fieldAt (by decide) 3) 4 ![1],
  call (equalLength.place (Fin.castAddEmb 2)) 6 ![3,4],clearAt 7,bitAt 8 true,
  call (chooseWord.place (Fin.castAddEmb 11)) 6 ![6,7,8],
  call (chooseWord.place (Fin.castAddEmb 11)) 5 ![5,7,6]]

def pairMatches (x y : List Bool) : Bool :=
  decide ((index 1 x).length=(index 1 y).length ∧ (index 3 x).length=(index 3 y).length)

def same : Operation 24 2 := operation sameCode (Fin.castAddEmb 7) 5
  (fun s=>if pairMatches (s 0) (s 1) then [true] else []) (by
    intro s
    change sameCode.eval s 5=if pairMatches (s 0) (s 1) then [true] else []
    by_cases l : (index 1 (s 0)).length=(index 1 (s 1)).length <;>
      by_cases r : (index 3 (s 0)).length=(index 3 (s 1)).length <;>
      simp (disch := decide) [sameCode,fieldAt,field,Operation.place,equalLength,chooseWord,operation,Function.update_of_ne,l,r,pairMatches])

def fetchCode : Command 5 24 := sequence [
  call (inputRest (by decide)) 3 ![2],call (inputRest (by decide)) 3 ![3],
  call (fetch (by decide)) 4 ![3,0],call same 4 ![4,1]]

def matchRow : Operation 29 3 := operation fetchCode (Fin.castAddEmb 2) 4
  (fun s=>if pairMatches (item (s 2) (s 0)) (s 1) then [true] else []) (by
    intro s
    change fetchCode.eval s 4=if pairMatches (item (s 2) (s 0)) (s 1) then [true] else []
    simp (disch := decide) [fetchCode,inputRest,fetch,Operation.place,restOp,WordRecords.get,same,operation,Function.update_of_ne,item,table,index] <;> rfl)

def rankCode : Command 5 35 := sequence [
  call (inputRest (by decide)) 2 ![0],call (inputRest (by decide)) 2 ![2],
  call (fetch (by decide)) 2 ![2,1],bitAt 3 true,call (collect (by decide) matchRow) 4 ![2,0,3,1]]

def rankWord (graph i : List Bool) := emitted matchRow (item graph i) graph 1 i.length

def evaluate : Operation 40 2 := operation rankCode (Fin.castAddEmb 3) 4
  (fun s=>rankWord (s 0) (s 1)) (by
    intro s
    change rankCode.eval s 4=rankWord (s 0) (s 1)
    simp (disch := decide) [rankCode,inputRest,fetch,Operation.place,restOp,WordRecords.get,collect,operation,Function.update_of_ne,rankWord,item,table,index])

theorem matching {l r e k} (ends : Fin e→Fin l×Fin r) (f : Coloring l r k) (i j : Fin e) :
    pairMatches (edge ends (some ∘ f.1) (some ∘ f.2) i) (edge ends (some ∘ f.1) (some ∘ f.2) j)=true ↔
      edgeColor ends f i=edgeColor ends f j := by
  have left (a b c d : List Bool) : index 1 (four a b c d)=b := (fields ..).2.1
  have right (a b c d : List Bool) : index 3 (four a b c d)=d := (fields ..).2.2.2
  simp [pairMatches,edge,left,right,mark,edgeColor,Prod.ext_iff,Fin.ext_iff]

theorem correct {l r e a} (ends : Fin e→Fin l×Fin r) (f : Coloring l r (64^a)) (i : Fin e) :
    let x := programData (k:=64^a) (edge ends (some ∘ f.1) (some ∘ f.2))
    (evaluate.eval ![x,List.replicate i.val true]).length=
      (indexInClass (fun j=>labelDigits (edgeColor ends f j)) i).val := by
  let colors := fun j=>labelDigits (edgeColor ends f j)
  let rows := edge ends (some ∘ f.1) (some ∘ f.2)
  let x := programData (k:=64^a) rows
  let test := ClassRank.agreesBefore colors i
  let cost (j : ℕ) := if test j then 1 else 0
  have atRow (j : ℕ) (h : j < i.val) : (matchRow.eval ![List.replicate j true,rows i,x]).length=cost j := by
    have valid := lt_trans h i.isLt
    let u : Fin e := ⟨j,valid⟩
    have pred : pairMatches (rows u) (rows i)=true ↔ test j := by
      simpa [test,ClassRank.agreesBefore,valid,colors] using matching ends f u i
    change (if pairMatches (item x (List.replicate u.val true)) (rows i) then [true] else []).length=_
    rw [itemValue rows u]
    by_cases ok : test j
    · simp [pred.mpr ok,cost,ok]
    · have bad : pairMatches (rows u) (rows i)=false := Bool.eq_false_iff.mpr (fun p=>ok (pred.mp p))
      simp [bad,cost,ok]
  change (emitted matchRow (item x (List.replicate i.val true)) x 1 (List.replicate i.val true).length).length=_
  rw [List.length_replicate,itemValue rows i,IndexedFold.length matchRow (rows i) x 1 cost i.val atRow (by intro j _; simp [cost]; split <;> decide),ClassRank.rank]
  exact (Finset.sum_boole (s:=Finset.range i.val) (p:=test) (R:=ℕ))

end Ssc.D1.RankMachine


