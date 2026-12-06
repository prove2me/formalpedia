-- Prove2me | Definitions.hex_93.hex_fa.Def_SscCoverFields
-- name    : SscCoverFields
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:32:22.572633+00:00
-- url     : https://prove2.me/theorems/93fa1a17-3f0f-5d7e-a256-f50dfc62a34a
-- title:
--   Encoded data of a Set Cover block
-- statement:
--   Word routines obtain the quotas and the endpoints of incidences from the incidence matrix.

import Definitions.hex_4f.hex_af.Def_SscCoverPool
import Definitions.hex_6b.hex_b7.Def_SscGridWireWord

namespace Ssc.CoverFields

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask CoverTests GridWireWord

def ctx (key : List Bool) := entry key 0
def groups (key : List Bool) := (entry key 1).length
def guesses (key : List Bool) := entry key 2
def elts (key : List Bool) := (entry (ctx key) 0).length
def setsN (key : List Bool) := (entry (ctx key) 1).length
def matrix (key : List Bool) := entry (ctx key) 2
def cap (key : List Bool) (i : ℕ) := (entry (entry (guesses key) 0) i).length
def quota (key : List Bool) (p q : ℕ) := (entry (entry (entry (guesses key) 1) p) q).length
def mask (key : List Bool) (p q : ℕ) := CoverPool.flag (elts key) (groups key) p q (matrix key)
def sizeOf (key : List Bool) (p q : ℕ) := tally (setsN key*elts key) (mask key p q)
def table (key : List Bool) (p q : ℕ) := WordSelection.table (setsN key*elts key) (mask key p q)
def width (key : List Bool) (p q : ℕ) := BlockDigits.width (sizeOf key p q) (quota key p q)
def ids (col : Bool) (key : List Bool) (p q : ℕ) := arrayWords (sizeOf key p q) (fun j=>
  let t := (entry (table key p q) j).length
  natWord (if col then t%(elts key) else t/(elts key)))
def piece (col : Bool) (key : List Bool) (p q : ℕ) :=
  let off := if col then Segments.offset (fun j=>width key j q) p else Segments.offset (width key p) q
  rawWords (natWord off) (natWord (width key p q))
    (rawWords (natWord (sizeOf key p q)) (natWord (quota key p q)) (ids col key p q))

def target (col : Bool) (key : List Bool) (h : ℕ) :=
  if col then make (elts key) (fun u=>decide (u%(groups key)=h)) else CoverTests.emptyMask (setsN key)
def desc (col : Bool) (key : List Bool) (h : ℕ) :=
  rawWords [col] (target col key h) (rawWords (natWord (if col then 0 else cap key h)) (natWord (groups key))
    (arrayWords (groups key) (fun j=>if col then piece true key j h else piece false key h j)))

variable {b : ℕ} {a : Store b→List Bool} {p q h : Store b→ℕ}

def groupCode (A : Routine a) : Number (fun x=>groups (a x)) := size (arg A 1)
def eltCode (A : Routine a) : Number (fun x=>elts (a x)) := size (arg (arg A 0) 0)
def setCode (A : Routine a) : Number (fun x=>setsN (a x)) := size (arg (arg A 0) 1)
def matrixCode (A : Routine a) : Routine (fun x=>matrix (a x)) := arg (arg A 0) 2
def capCode (A : Routine a) (H : Number h) : Number (fun x=>cap (a x) (h x)) := size (selectWord (arg (arg A 2) 0) H)
def quotaCode (A : Routine a) (P : Number p) (Q : Number q) : Number (fun x=>quota (a x) (p x) (q x)) :=
  size (selectWord (selectWord (arg (arg A 2) 1) P) Q)

noncomputable def sizeCode (A : Routine a) (P : Number p) (Q : Number q) : Number (fun x=>sizeOf (a x) (p x) (q x)) :=
  CoverPool.numberOf (eltCode A) (setCode A) (groupCode A) P Q (matrixCode A)

noncomputable def tableCode (A : Routine a) (P : Number p) (Q : Number q) : Routine (fun x=>table (a x) (p x) (q x)) :=
  CoverPool.tableOf (eltCode A) (setCode A) (groupCode A) P Q (matrixCode A)

noncomputable def widthCode (alu : BinaryMagnitude.Sound) : WidthCode width :=
  fun A P Q=>BlockDigits.widthCode alu (sizeCode A P Q) (quotaCode A P Q)

noncomputable def idCode (col : Bool) (A : Routine a) (P : Number p) (Q : Number q) :
    Routine (fun x=>ids col (a x) (p x) (q x)) := by
  let table := tableCode A P Q
  let n := lift (eltCode A)
  let t := size (selectWord (lift table) (headIndex b))
  cases col with
  | false =>
    apply (writeArray (quotient t n) (sizeCode A P Q)).convert
    intro x; simp only [ids,Bool.false_eq_true,if_false,Fin.tail_cons,Fin.cons_zero,lengthNat]; rfl
  | true =>
    apply (writeArray (remainder t n) (sizeCode A P Q)).convert
    intro x; simp only [ids,if_true,Fin.tail_cons,Fin.cons_zero,lengthNat]; rfl

noncomputable def pieceCode (alu : BinaryMagnitude.Sound) (col : Bool) (A : Routine a) (P : Number p) (Q : Number q) :
    Routine (fun x=>piece col (a x) (p x) (q x)) := by
  let W : WidthCode width := @widthCode alu
  let rest := triple (sizeCode A P Q) (quotaCode A P Q) (idCode col A P Q)
  cases col with
  | false => exact triple (rowWidth W A P Q) (W A P Q) rest
  | true => exact triple (colWidth W A Q P) (W A P Q) rest

noncomputable def targetCode (col : Bool) (A : Routine a) (H : Number h) :
    Routine (fun x=>target col (a x) (h x)) := by
  cases col with
  | false => exact noneSelected (setCode A)
  | true =>
    apply (tab (eqTest (remainder (headIndex b) (lift (groupCode A))) (lift H)) (eltCode A)).convert
    intro x; simp only [target,if_true,Fin.tail_cons,Fin.cons_zero,lengthNat]

noncomputable def description (alu : BinaryMagnitude.Sound) (col : Bool) (A : Routine a) (H : Number h) :
    Routine (fun x=>desc col (a x) (h x)) := by
  let z := groupCode A
  let target := targetCode col A H
  cases col with
  | false =>
    let part := pieceCode alu false (lift A) (lift H) (headIndex b)
    apply (triple (literal [false]) target (triple (capCode A H) z (writeArray part z))).convert
    intro x; simp only [desc,Bool.false_eq_true,if_false,Fin.tail_cons,Fin.cons_zero,lengthNat]
  | true =>
    let part := pieceCode alu true (lift A) (headIndex b) (lift H)
    apply (triple (literal [true]) target (triple (constant 0) z (writeArray part z))).convert
    intro x; simp only [desc,if_true,Fin.tail_cons,Fin.cons_zero,lengthNat]

end Ssc.CoverFields


