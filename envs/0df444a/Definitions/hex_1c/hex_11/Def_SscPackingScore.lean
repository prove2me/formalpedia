-- Prove2me | Definitions.hex_1c.hex_11.Def_SscPackingScore
-- name    : SscPackingScore
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:04.177623+00:00
-- url     : https://prove2.me/theorems/1c1186d8-358c-5541-ad25-75138252497e
-- title:
--   Table evaluation of conditional expectations
-- statement:
--   Nested bounded loops sum the contributions of all ordered pairs of edges from a serialized table.

import Definitions.hex_cb.hex_3c.Def_SscPackingPair
import Definitions.hex_32.hex_40.Def_SscIndexedFold

namespace Ssc.D1.PackingScore

open WordCode WordCode.WordProcedure WordCode.Resources WordRecords PackingPair IndexedFold

set_option maxRecDepth 4096
set_option maxHeartbeats 950000

def env (colors count table : List Bool) := framed colors (framed count table)
def colors (input : List Bool) := start input
def count (input : List Bool) := start (rest input)
def table (input : List Bool) := rest (rest input)
def item (input idx : List Bool) := index idx.length (table input)

theorem atIndex {e} (f : Fin e→List Bool) (i : Fin e) :
    index i.val (stream (List.ofFn f) [])=f i := by
  let xs := List.ofFn f
  have n : i.val<xs.length := by simpa [xs] using i.isLt
  have eq := List.take_append_drop i.val xs
  rw [List.drop_eq_getElem_cons n] at eq
  have take : i.val=(xs.take i.val).length := by simp [List.length_take,min_eq_left n.le]
  have result := WordRecords.lookup (xs.take i.val) (xs.drop (i.val+1)) xs[i.val] [] (List.replicate i.val true) (List.length_replicate.trans take)
  rw [eq] at result
  change start (skipWords (List.replicate i.val true).length (stream xs []))=xs[i.val] at result
  change start (skipWords i.val (stream xs []))=f i
  rw [List.length_replicate] at result
  exact result.trans (by simp [xs])

def programData {e k} (f : Fin e→List Bool) := env (List.replicate k true) (List.replicate e true) (stream (List.ofFn f) [])

theorem parameters {e k} (f : Fin e→List Bool) :
    let x := programData (k:=k) f
    colors x=List.replicate k true ∧ count x=List.replicate e true ∧ table x=stream (List.ofFn f) [] := by
  simp [programData,env,colors,count,table,WordRecords.split]

theorem itemValue {e k} (f : Fin e→List Bool) (i : Fin e) :
    item (programData (k:=k) f) (List.replicate i.val true)=f i := by
  rw [item,List.length_replicate,(parameters (k:=k) f).2.2,atIndex]

def inputHead {w} (h : 8≤w) := headOp.place (Fin.castLEEmb h)
def inputRest {w} (h : 8≤w) := restOp.place (Fin.castLEEmb h)
def fetch {w} (h : 13≤w) := WordRecords.get.place (Fin.castLEEmb h)
def mul {w} (h : 5≤w) := (binary BinaryWord.broadcast).place (Fin.castLEEmb h)

def termCode : Command 6 32 := sequence [
  call (inputHead (by decide)) 3 ![2],call (inputRest (by decide)) 4 ![2],
  call (inputRest (by decide)) 4 ![4],call (fetch (by decide)) 5 ![4,0],call pair 5 ![1,5,3]]

def term : Operation 38 3 := operation termCode (Fin.castAddEmb 3) 5 (fun s=>PackingPair.pairWord (s 1) (item (s 2) (s 0)) (colors (s 2))) (by
  intro s
  change termCode.eval s 5=PackingPair.pairWord (s 1) (item (s 2) (s 0)) (colors (s 2))
  simp (disch := decide) [termCode,inputHead,inputRest,fetch,Operation.place,WordRecords.get,headOp,restOp,pair,operation,Function.update_of_ne,item,index,colors,table])

def rowCode : Command 8 44 := sequence [
  call (inputHead (by decide)) 3 ![1],call (inputRest (by decide)) 4 ![1],call (inputHead (by decide)) 5 ![4],
  call (inputRest (by decide)) 4 ![4],call (fetch (by decide)) 6 ![4,0],
  call (mul (by decide)) 7 ![3,3],call (collect (by decide) term) 7 ![6,1,7,5]]

def row (i x : List Bool) := emitted term (item x i) x ((colors x).length*(colors x).length) (count x).length

def rowOp : Operation 52 3 := operation rowCode (Fin.castAddEmb 5) 7 (fun s=>row (s 0) (s 1)) (by
  intro s
  change rowCode.eval s 7=row (s 0) (s 1)
  simp (disch := decide) [rowCode,inputHead,inputRest,fetch,mul,Operation.place,headOp,restOp,WordRecords.get,binary,BinaryWord.broadcast,
    operation,collect,Function.update_of_ne,UnaryArithmetic.sizeCopies,row,item,index,colors,table,count])

def scoreCode : Command 6 58 := sequence [
  call (inputHead (by decide)) 1 ![0],call (inputRest (by decide)) 2 ![0],call (inputHead (by decide)) 2 ![2],
  call (mul (by decide)) 3 ![1,1],call (mul (by decide)) 3 ![3,2],call (collect (by decide) rowOp) 5 ![0,0,3,2]]

def total (x : List Bool) := emitted rowOp x x ((count x).length*((colors x).length*(colors x).length)) (count x).length

def evaluate : Operation 64 1 := operation scoreCode (Fin.castAddEmb 5) 5 (fun s=>total (s 0)) (by
  intro s
  change scoreCode.eval s 5=total (s 0)
  simp (disch := decide) [scoreCode,inputHead,inputRest,mul,Operation.place,headOp,restOp,binary,BinaryWord.broadcast,
    operation,collect,Function.update_of_ne,UnaryArithmetic.sizeCopies,total,colors,count])

end Ssc.D1.PackingScore


