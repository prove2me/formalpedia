-- Prove2me | Definitions.hex_c2.hex_54.Def_SscPlacementTable
-- name    : SscPlacementTable
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:15.37881+00:00
-- url     : https://prove2.me/theorems/c254fc8b-b302-5129-a056-85be1d91875b
-- title:
--   Tape table of oriented edge addresses
-- statement:
--   Builds the full table of numerical keys and slots and relates each entry to the formal assignment map under the packing size bound.

import Definitions.hex_97.hex_35.Def_SscPlacementNumber
import Definitions.hex_a8.hex_69.Def_SscRankMachine

namespace Ssc.D1.PlacementTable

open WordCode WordCode.WordFunction WordCode.WordProcedure WordRecords PackingPair PackingScore PlacementArithmetic

def cells (graph : List Bool) := (count graph).length
def budget (graph : List Bool) := 3*cells graph
def rowBound (graph : List Bool) := 6*budget graph+3

def rowsWord {n} {f : Store n→List Bool} (F : Routine f) : Number (fun s=>cells (f s)) :=
  size (firstWord (tailWords F))

def boundWord {n} {f : Store n→List Bool} (F : Routine f) : Number (fun s=>budget (f s)) :=
  times (constant 3) (rowsWord F)

def boundRecord {n} {f : Store n→List Bool} (F : Routine f) : Number (fun s=>rowBound (f s)) :=
  plus (times (constant 6) (boundWord F)) (constant 3)

def inputRow (graph : List Bool) (i : ℕ) := index i (table graph)

def readRow {n} {f : Store n→List Bool} {i : Store n→ℕ} (F : Routine f) (I : Number i) :
    Routine (fun s=>inputRow (f s) (i s)) := selectWord (tailWords (tailWords F)) I

def labelAt (field : ℕ) (graph : List Bool) (i : ℕ) := (index field (inputRow graph i)).length-1

def readLabel {n} {f : Store n→List Bool} {i : Store n→ℕ} (field : ℕ) (F : Routine f) (I : Number i) :
    Number (fun s=>labelAt field (f s) (i s)) := predWord (size (selectWord (readRow F I) (constant field)))

def record (key slot : ℕ) := framed (natWord key) (natWord slot)

def address (graph : List Bool) (a i : ℕ) :=
  let x := labelAt 1 graph i
  let y := labelAt 3 graph i
  let rank := (RankMachine.rankWord graph (natWord i)).length
  let H := packetCopies (cells graph) a
  record (min (budget graph) (PlacementNumber.keyValue x y rank H a))
    (min (budget graph) (PlacementNumber.slotValue x y rank H a))

def makeAddress : Routine (fun s : Store 3=>address (s 1) (s 2).length (s 0).length) :=
  let F : Routine (fun s : Store 3=>s 1) := argument 1
  let I := size (argument (0:Fin 3))
  let A := size (argument (2:Fin 3))
  let V := size (two (checked RankMachine.evaluate) F I)
  let left := readLabel 1 F I
  let right := readLabel 3 F I
  let H := PlacementNumber.copies (rowsWord F) A
  let cap := boundWord F
  framedWord (PlacementNumber.key left right V H A cap) (PlacementNumber.slot left right V H A cap)

def addressTable (graph : List Bool) (a : ℕ) :=
  stream ((List.range (cells graph)).map (address graph a)) []

private theorem framedSize (x y : List Bool) : (framed x y).length=2*x.length+1+y.length := by
  simp [framed]; omega

theorem addressSize (graph : List Bool) (a i : ℕ) : (framed (address graph a i) []).length≤rowBound graph := by
  dsimp only [address,record]
  rw [framedSize,framedSize,lengthNat,lengthNat,List.length_nil]
  unfold rowBound
  omega

theorem appendFrames (xs : List (List Bool)) : xs.flatMap (fun x=>framed x [])=stream xs [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,ih]
    change framed x []++stream xs []=framed x (stream xs [])
    simp [framed,List.append_assoc]

def packAddresses : Routine (fun s : Store 2=>addressTable (s 0) (s 1).length) := by
  let body := framedWord makeAddress (literal [])
  apply (mapWithin body (boundRecord (argument 0)) (rowsWord (argument 0))).convert
  intro s
  change (List.range (cells (s 0))).flatMap (fun i=>(framed (address (s 0) (s 1).length (natWord i).length) []).take (rowBound (s 0)))=_
  simp only [lengthNat,List.take_of_length_le (addressSize ..)]
  unfold addressTable
  rw [←appendFrames,List.flatMap_map]

theorem correct {l r e a} (ends : Fin e→Fin l×Fin r) (f : Coloring l r (64^a)) (i : Fin e)
    (room : packetCopies e a*4096^a*2^a≤3*e) :
    let graph := programData (k:=64^a) (edge ends (some ∘ f.1) (some ∘ f.2))
    let place := assignedSlot (Nat.zero_lt_succ (2*e/((64^a*64^a)*2^a))) (fun j=>labelDigits (edgeColor ends f j)) i
    address graph a i.val=record (PlacementDigits.keyNumber place.1) place.2.val := by
  let rows := edge ends (some ∘ f.1) (some ∘ f.2)
  let graph := programData (k:=64^a) rows
  let H := packetCopies e a
  have positive : 0<H := Nat.zero_lt_succ _
  let colors := edgeColor ends f
  let labels := fun j=>labelDigits (colors j)
  let rank := (indexInClass labels i).val
  let place := assignedSlot positive labels i
  have n : cells graph=e := (congrArg List.length (parameters (k:=64^a) rows).2.1).trans List.length_replicate
  have row : inputRow graph i.val=rows i := by
    unfold inputRow; rw [(parameters (k:=64^a) rows).2.2,atIndex]
  have lval : labelAt 1 graph i.val=(colors i).1.val := by
    rw [labelAt,row]; change (index 1 (four ..)).length-1=_
    rw [(fields ..).2.1]; simp [PackingMachine.mark,colors,edgeColor]
  have rval : labelAt 3 graph i.val=(colors i).2.val := by
    rw [labelAt,row]; change (index 3 (four ..)).length-1=_
    rw [(fields ..).2.2.2]; simp [PackingMachine.mark,colors,edgeColor]
  have v : (RankMachine.rankWord graph (natWord i.val)).length=rank := RankMachine.correct ends f i
  have keySlot := PlacementNumber.numbered positive colors i
  have bounds : PlacementDigits.keyNumber place.1 < H*4096^a := ((NetworkOrder.keys H a 64).decode.symm place.1).isLt
  have lo : 1≤H*4096^a := Nat.mul_pos positive (Nat.pow_pos (by decide))
  have twoPos : 1≤2^a := Nat.two_pow_pos _
  have ks : PlacementDigits.keyNumber place.1≤3*e := by
    exact bounds.le.trans ((Nat.le_mul_of_pos_right _ twoPos).trans room)
  have ss : place.2.val≤3*e := place.2.isLt.le.trans ((Nat.le_mul_of_pos_left _ lo).trans room)
  change address graph a i.val=record (PlacementDigits.keyNumber place.1) place.2.val
  dsimp only [address,budget]
  rw [n,lval,rval,v,show packetCopies e a=H from rfl,keySlot.1,keySlot.2,min_eq_right ks,min_eq_right ss]

end Ssc.D1.PlacementTable


