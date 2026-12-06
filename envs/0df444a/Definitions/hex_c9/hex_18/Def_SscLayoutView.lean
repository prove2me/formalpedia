-- Prove2me | Definitions.hex_c9.hex_18.Def_SscLayoutView
-- name    : SscLayoutView
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:19.204827+00:00
-- url     : https://prove2.me/theorems/c91803c1-a7a4-55cd-a997-9d2c2afa0a7d
-- title:
--   Reading the computed packing layout
-- statement:
--   Polynomial word functions obtain the endpoint groups, vertex groups and address of each edge from the stored packing result.

import Definitions.hex_0a.hex_d4.Def_SscTileCoordinates
import Definitions.hex_2f.hex_d0.Def_SscPortDirectory

namespace Ssc.D1.LayoutView

open WordCode WordCode.WordFunction WordCode.WordRecords TileCoordinates PlacementDigits

def stored {l r n a H} (colors : Coloring l r (64^a)) (place : Fin n→(Fin H×Labels a 64)×Fin (2^a)) :=
  framed (ColorMachine.response colors) (packed (fun i=>PlacementTable.record (keyNumber (place i).1) (place i).2.val))

def keyAt (raw : List Bool) (e : ℕ) := (start (PackingPair.index e (rest raw))).length
def slotAt (raw : List Bool) (e : ℕ) := (rest (PackingPair.index e (rest raw))).length
def vertexAt (col : Bool) (raw : List Bool) (i : ℕ) :=
  (PackingPair.index i (if col then rest (start raw) else start (start raw))).length

def wireGroup (col : Bool) (raw : List Bool) (a phase e : ℕ) :=
  let z := sides (keyAt raw e) (slotAt raw e) a phase
  if col then z.2 else z.1

def vertexGroup (col : Bool) (raw : List Bool) (phase i : ℕ) := digit 64 (vertexAt col raw i) phase

variable {n : ℕ} {x : Store n→List Bool} {e a i : Store n→ℕ}

def key (X : Routine x) (E : Number e) : Number (fun s=>keyAt (x s) (e s)) :=
  size (firstWord (selectWord (tailWords X) E))
def slot (X : Routine x) (E : Number e) : Number (fun s=>slotAt (x s) (e s)) :=
  size (tailWords (selectWord (tailWords X) E))

def wire (col : Bool) (X : Routine x) (A : Number a) (I : Number i) (E : Number e) :
    Number (fun s=>wireGroup col (x s) (a s) (i s) (e s)) := by
  cases col
  · exact rowWord (key X E) (slot X E) A I
  · exact colWord (key X E) (slot X E) A I

def vertex (col : Bool) (X : Routine x) (I : Number i) (E : Number e) :
    Number (fun s=>vertexGroup col (x s) (i s) (e s)) := by
  cases col
  · exact PlacementArithmetic.digits (constant 64) (size (selectWord (firstWord (firstWord X)) E)) I
  · exact PlacementArithmetic.digits (constant 64) (size (selectWord (tailWords (firstWord X)) E)) I

theorem locations {l r n a H} (colors : Coloring l r (64^a)) (place : Fin n→(Fin H×Labels a 64)×Fin (2^a)) (e : Fin n) :
    let raw := stored colors place
    keyAt raw e.val=keyNumber (place e).1 ∧ slotAt raw e.val=(place e).2.val := by
  let f (j : Fin n) := PlacementTable.record (keyNumber (place j).1) (place j).2.val
  have idx : PackingPair.index e.val (packed f)=f e := PackingScore.atIndex f e
  simp only [stored,keyAt,slotAt,WordRecords.split]
  change (start (PackingPair.index e.val (packed f))).length=_ ∧ (rest (PackingPair.index e.val (packed f))).length=_
  rw [idx]; simp [f,PlacementTable.record,WordRecords.split]

theorem sidesOf {l r n a H} (colors : Coloring l r (64^a)) (place : Fin n→(Fin H×Labels a 64)×Fin (2^a)) (i : Fin a) (e : Fin n) :
    let raw := stored colors place
    let L : TileLayout (Fin H×Labels a 64) n a 64 := ⟨place,fun k=>k.2 i,i⟩
    wireGroup false raw a i.val e.val=(L.rowSide e).val ∧ wireGroup true raw a i.val e.val=(L.colSide e).val := by
  have xy := locations colors place e
  dsimp only [wireGroup]
  rw [xy.1,xy.2]
  exact ⟨congrArg Prod.fst (realSides place i e),congrArg Prod.snd (realSides place i e)⟩

theorem labelsOf {l r n a H} (colors : Coloring l r (64^a)) (place : Fin n→(Fin H×Labels a 64)×Fin (2^a)) (i : Fin a) :
    let raw := stored colors place
    (∀j : Fin l,vertexGroup false raw i.val j.val=(finFunctionFinEquiv.symm (colors.1 j) i).val) ∧
      ∀j : Fin r,vertexGroup true raw i.val j.val=(finFunctionFinEquiv.symm (colors.2 j) i).val := by
  constructor <;> intro j <;> simp only [vertexGroup,vertexAt,stored,ColorMachine.response,WordRecords.split,Bool.false_eq_true,if_false,if_true,colorValue] <;> rfl

theorem plan {l r e a : ℕ} (ends : Fin e→Fin l×Fin r) :
    let colors := greedyColoring ends (64^a) (Nat.pow_pos (by decide : 0<64))
    let place := assignedSlot (Nat.zero_lt_succ (2*e/((64^a*64^a)*2^a))) (fun j=>labelDigits (edgeColor ends colors j))
    PackingPlanMachine.answer (a:=a) ends=stored colors place := by
  simp only [PackingPlanMachine.answer,stored,packed,List.ofFn_eq_map] <;> rfl

end Ssc.D1.LayoutView


