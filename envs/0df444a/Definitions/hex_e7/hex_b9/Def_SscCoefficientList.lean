-- Prove2me | Definitions.hex_e7.hex_b9.Def_SscCoefficientList
-- name    : SscCoefficientList
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:43.836531+00:00
-- url     : https://prove2.me/theorems/e7b98630-efb4-51be-ba97-41900f6c72dd
-- title:
--   Integer polynomial coefficient records
-- statement:
--   Indexes the encoded coefficient sequence and computes every coefficient of its product with a linear polynomial.

import Definitions.hex_6b.hex_e1.Def_SscBinaryRat
import Definitions.hex_f0.hex_83.Def_SscWordArray
import Definitions.hex_f8.hex_82.Def_SscGridEvaluation

namespace Ssc.D1.CoefficientList

open WordCode WordCode.WordFunction WordCode.WordRecords

def table {α} (enc : α→List Bool) (xs : List α) := framed (natWord xs.length) (stream (xs.map enc) [])
def width (raw : List Bool) := (start raw).length
def field (raw : List Bool) (i : ℕ) := PackingPair.index i (rest raw)
def emit (n : ℕ) (f : ℕ→List Bool) := framed (natWord n) (arrayWords n f)

@[simp] theorem widthTable {α} (enc : α→List Bool) (xs : List α) : width (table enc xs)=xs.length := by
  simp only [width,table,(split ..).1,lengthNat]

theorem emptyIndex (i : ℕ) : PackingPair.index i []=[] := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem indexStream {α} (enc : α→List Bool) (xs : List α) (i : ℕ) :
    PackingPair.index i (stream (xs.map enc) [])=(xs[i]?.map enc).getD [] := by
  induction xs generalizing i with
  | nil => simpa [stream] using emptyIndex i
  | cons x xs ih =>
    cases i with
    | zero => exact (split ..).1
    | succ i =>
      change PackingPair.index i (rest (framed (enc x) (stream (xs.map enc) [])))=_
      rw [(split ..).2]; exact ih i

theorem fieldTable {α} (enc : α→List Bool) (xs : List α) (i : ℕ) :
    field (table enc xs) i=(xs[i]?.map enc).getD [] := by rw [field,table,(split ..).2,indexStream]

theorem exactTable {α} (enc : α→List Bool) (xs : List α) (f : ℕ→List Bool)
    (ok : ∀j : Fin xs.length,f j.val=enc xs[j.val]) : emit xs.length f=table enc xs := by
  unfold emit table
  rw [arrayEq f (fun j : Fin xs.length=>enc xs[j.val]) ok]
  apply congrArg (framed (natWord xs.length))
  unfold packed; apply congrArg (fun ls=>stream ls [])
  apply List.ext_getElem <;> simp

def get {α} (zero : α) (xs : List α) (j : ℕ) := xs[j]?.getD zero

def coefficient (raw : List Bool) (i : ℕ) := BinaryInt.value (field raw i)

theorem coeffTable (xs : List ℤ) (j : ℕ) : coefficient (table BinaryInt.write xs) j=get 0 xs j := by
  rw [coefficient,fieldTable,get]; cases xs[j]? <;> simp [show BinaryInt.value []=0 from rfl]

def previous (raw : List Bool) (i : ℕ) := if i=0 then (0:ℤ) else coefficient raw (i-1)

variable {n : ℕ} {x : Store n→List Bool} {i : Store n→ℕ} {b m : Store n→ℤ}

def pred (I : Number i) : Number (fun s=>i s-1) :=
  (size (BinaryMagnitude.skip I (constant 1))).convert (fun s=>by simp)

noncomputable def integer (sound : BinaryMagnitude.Sound) (X : Routine x) (I : Number i) :
    BinaryInt.Parts (fun s=>coefficient (x s) (i s)) :=
  BinaryInt.parse sound (selectWord (tailWords X) I)

noncomputable def last (sound : BinaryMagnitude.Sound) (X : Routine x) (I : Number i) :
    BinaryInt.Parts (fun s=>previous (x s) (i s)) :=
  (BinaryRat.chooseInt (eqTest I (constant 0)) (BinaryInt.constInt 0) (integer sound X (pred I))).convert (fun s=>by simp [previous])

noncomputable def row {n} {b m : Store n→ℤ} {x : Store n→List Bool} (sound : BinaryMagnitude.Sound)
    (B : BinaryInt.Parts b) (M : BinaryInt.Parts m) (X : Routine x) :
    Routine (fun s=>emit (width (x s)+1) (fun i=>BinaryInt.write (b s*coefficient (x s) i+m s*previous (x s) i))) := by
  let liftZ {f : Store n→ℤ} (Z : BinaryInt.Parts f) : BinaryInt.Parts (fun s : Store (n+1)=>f (Fin.tail s)) := ⟨lift Z.positive,lift Z.negative⟩
  let i := size (argument (0:Fin (n+1)))
  let coeff := BinaryInt.add sound (BinaryInt.mul sound (liftZ B) (integer sound (lift X) i)) (BinaryInt.mul sound (liftZ M) (last sound (lift X) i))
  let count := plus (size (firstWord X)) (constant 1)
  apply (framedWord count (writeArray coeff.word count)).convert
  intro s; simp only [emit,width,Fin.tail_cons,Fin.cons_zero,lengthNat]

end Ssc.D1.CoefficientList


