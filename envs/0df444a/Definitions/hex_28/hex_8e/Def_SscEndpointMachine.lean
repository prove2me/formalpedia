-- Prove2me | Definitions.hex_28.hex_8e.Def_SscEndpointMachine
-- name    : SscEndpointMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:40.572433+00:00
-- url     : https://prove2.me/theorems/288e53fc-0a80-5197-abe4-27a2c2bc155f
-- title:
--   Building the initial edge table from ports
-- statement:
--   Recovers both endpoints for every edge from the ordered port directory and constructs the input table of the packing routine.

import Definitions.hex_2f.hex_d0.Def_SscPortDirectory
import Definitions.hex_d1.hex_ed.Def_SscPackingChoice
import Definitions.hex_f0.hex_89.Def_SscPlacementArithmetic

namespace Ssc.D1.EndpointMachine

open WordCode WordCode.WordFunction WordCode.WordRecords PackingChoice PackingPair PackingScore PortDirectory

def edges (raw : List Bool) := (start raw).length
def left (raw : List Bool) := (start (rest raw)).length
def right (raw : List Bool) := (start (rest (rest raw))).length
def ltape (raw : List Bool) := start (rest (rest (rest raw)))
def rtape (raw : List Bool) := rest (rest (rest (rest raw)))

def readEdges {n} {f : Store n→List Bool} (F : Routine f) : Number (fun s=>edges (f s)) := size (firstWord F)
def readLeft {n} {f : Store n→List Bool} (F : Routine f) : Number (fun s=>left (f s)) := size (firstWord (tailWords F))
def readRight {n} {f : Store n→List Bool} (F : Routine f) : Number (fun s=>right (f s)) := size (firstWord (tailWords (tailWords F)))

def leftSide {n} {f : Store n→List Bool} (F : Routine f) : Routine (fun s=>ltape (f s)) :=
  firstWord (tailWords (tailWords (tailWords F)))
def rightSide {n} {f : Store n→List Bool} (F : Routine f) : Routine (fun s=>rtape (f s)) :=
  tailWords (tailWords (tailWords (tailWords F)))

def cell (raw : List Bool) (e : ℕ) :=
  PackingPair.four (natWord (owner (ltape raw) (left raw) e)) []
    (natWord (owner (rtape raw) (right raw) e)) []

def makeCell {n} {f : Store n→List Bool} {i : Store n→ℕ} (F : Routine f) (I : Number i) :
    Routine (fun s=>cell (f s) (i s)) :=
  let L := ownerWord (leftSide F) (readLeft F) I
  let R := ownerWord (rightSide F) (readRight F) I
  framedWord L (framedWord (literal []) (framedWord R (framedWord (literal []) (literal []))))

def allowance (raw : List Bool) := 4*(left raw+right raw)+9

def endpointTable (raw : List Bool) :=
  (List.range (edges raw)).flatMap (fun i=>(framed (cell raw i) []).take (allowance raw))

def makeTable {n} {f : Store n→List Bool} (F : Routine f) : Routine (fun s=>endpointTable (f s)) := by
  let body := framedWord (makeCell (lift F) (size (argument 0))) (literal [])
  let budget := plus (times (constant 4) (plus (readLeft F) (readRight F))) (constant 9)
  apply (mapWithin body budget (readEdges F)).convert
  intro s; simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,endpointTable,allowance]

def data (raw : List Bool) (a : ℕ) := env (natWord (min (3*edges raw) (64^a))) (natWord (edges raw)) (endpointTable raw)

def makeData {n} {f : Store n→List Bool} {a : Store n→ℕ} (F : Routine f) (A : Number a) : Routine (fun s=>data (f s) (a s)) :=
  framedWord (cappedPower (constant 64) A (times (constant 3) (readEdges F))) (framedWord (readEdges F) (makeTable F))

theorem fields (e l r : ℕ) (x y : List Bool) :
    let s := envelope e l r x y
    edges s=e ∧ left s=l ∧ right s=r ∧ ltape s=x ∧ rtape s=y := by
  simp [edges,left,right,ltape,rtape,envelope,WordRecords.split]

private theorem frameLength (x y : List Bool) : (framed x y).length=2*x.length+1+y.length := by simp [framed]; omega

theorem owners {l r e : ℕ} (lp : Fin l→List (Fin e)) (rp : Fin r→List (Fin e)) (ld : Fin l→List Bool)
    (rd : Fin r→List Bool) (ends : Fin e→Fin l×Fin r)
    (locL : ∀v j,j∈lp v ↔ v=(ends j).1) (locR : ∀v j,j∈rp v ↔ v=(ends j).2) (i : Fin e) :
    let raw := envelope e l r (side lp ld) (side rp rd)
    cell raw i.val=edge ends (fun _=>none (α:=Fin 1)) (fun _=>none) i := by
  let raw := envelope e l r (side lp ld) (side rp rd)
  have h := fields e l r (side lp ld) (side rp rd)
  change PackingPair.four (natWord (owner (ltape raw) (left raw) i.val)) [] (natWord (owner (rtape raw) (right raw) i.val)) []=_
  rw [h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,numbered lp ld i (ends i).1 (fun v=>(locL v i)),numbered rp rd i (ends i).2 (fun v=>(locR v i))]
  rfl

theorem table {l r e a : ℕ} (lp : Fin l→List (Fin e)) (rp : Fin r→List (Fin e)) (ld : Fin l→List Bool)
    (rd : Fin r→List Bool) (ends : Fin e→Fin l×Fin r)
    (locL : ∀v j,j∈lp v ↔ v=(ends j).1) (locR : ∀v j,j∈rp v ↔ v=(ends j).2) (small : 64^a≤3*e) :
    let raw := envelope e l r (side lp ld) (side rp rd)
    data raw a=graph ends ((fun _=>none,fun _=>none) : Marks l r (64^a)) := by
  let raw := envelope e l r (side lp ld) (side rp rd)
  have h := fields e l r (side lp ld) (side rp rd)
  let blank := edge ends (fun _=>none (α:=Fin (64^a))) (fun _=>none)
  have cap (i : Fin e) : (framed (blank i) []).length≤allowance raw := by
    unfold allowance
    rw [h.2.1,h.2.2.1]
    dsimp only [blank,edge,PackingPair.four,PackingMachine.mark]
    simp only [frameLength,List.length_replicate,List.length_nil]
    have L := (ends i).1.isLt
    have R := (ends i).2.isLt
    omega
  have row (i : Fin e) : cell raw i.val=blank i := owners lp rp ld rd ends locL locR i
  have tab : endpointTable raw=stream (List.ofFn blank) [] := by
    unfold endpointTable
    rw [h.1,show List.range e=(List.finRange e).map Fin.val by simp,List.flatMap_map,List.ofFn_eq_map]
    change (List.finRange e).flatMap (fun i=>(framed (cell raw i.val) []).take (allowance raw))=_
    simp only [row,List.take_of_length_le (cap _)]
    have combine (ls : List (Fin e)) : ls.flatMap (fun i=>framed (blank i) [])=stream (ls.map blank) [] := by
      induction ls with
      | nil => rfl
      | cons i ls ih =>
        rw [List.flatMap_cons,ih]
        change framed (blank i) []++stream (ls.map blank) []=framed (blank i) (stream (ls.map blank) [])
        simp [framed,List.append_assoc]
    exact combine _
  change env (natWord (min (3*edges raw) (64^a))) (natWord (edges raw)) (endpointTable raw)=_
  rw [h.1,min_eq_right small,tab]; rfl

end Ssc.D1.EndpointMachine


