-- Prove2me | Definitions.hex_3d.hex_7e.Def_SscTourFields
-- name    : SscTourFields
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:40:42.388434+00:00
-- url     : https://prove2.me/theorems/3d7e1cc1-d2ab-551a-989c-00da4b2f6470
-- title:
--   Decoding blocks of ranked subsets
-- statement:
--   Construct the physical words for the input fields and recover each chosen triple from its combinatorial rank.

import Definitions.hex_1f.hex_d9.Def_SscTourPool
import Definitions.hex_e2.hex_4a.Def_SscTourWires
import Definitions.hex_cc.hex_99.Def_SscTourTuple
import Definitions.hex_93.hex_fa.Def_SscCoverFields

namespace Ssc.TourFields

open D1 WordCode WordFunction WordSelection SetMask TapeTask CoverQueryTask GridWireWord Segments GridPorts

def key (n h z : ℕ) (data guess : List Bool) := rawWords (natWord n) (natWord h) (rawWords (natWord z) data guess)
def n (k : List Bool) := (entry k 0).length
def height (k : List Bool) := (entry k 1).length
def z (k : List Bool) := (entry (entry k 2) 0).length
def data (k : List Bool) := entry (entry k 2) 1
def guess (k : List Bool) := entry (entry k 2) 2
def slot (z i p q : ℕ) := (i*z+p)*z+q
def quota (k : List Bool) (i p q : ℕ) := CoverGuess.value (n k) (guess k) (slot (z k) i p q)
def count (k : List Bool) := n k*(n k*n k)
def flag (k : List Bool) (i p q : ℕ) := TourPool.flag (n k) (z k) (height k) i p q (data k)
def sizeOf (k : List Bool) (i p q : ℕ) := tally (count k) (flag k i p q)
def ids (k : List Bool) (i p q : ℕ) := table (count k) (flag k i p q)
def unit (k : List Bool) (i p q : ℕ) := BlockDigits.width (sizeOf k i p q) (quota k i p q)
def offsetAt (k : List Bool) (i p q : ℕ) := offset (fun j=>unit k j p q) i
def width (k : List Bool) (p q : ℕ) := offsetAt k (height k+1) p q
def wire (k : List Bool) := TourWires.cell (z k) (width k)
def inner (k : List Bool) (i p q : ℕ) (w : List Bool) := BlockDigits.slice w (offsetAt k i p q) (unit k i p q)
def bitmap (k : List Bool) (i p q : ℕ) (raw : List Bool) :=
  UnrankWord.decoded (threeWords (natWord (sizeOf k i p q)) (natWord (quota k i p q)) (inner k i p q raw))
def picked (k : List Bool) (i p q : ℕ) (w : List Bool) (t : ℕ) :=
  decide (0<tally (sizeOf k i p q) (fun j=>atBit (bitmap k i p q w) j && decide ((entry (ids k i p q) j).length=t)))

attribute [local irreducible] UnrankWord.decoded TourPool.good TourPool.flag

variable {b : ℕ} {k w : Store b→List Bool} {i p q t : Store b→ℕ}
def nCode (K : Routine k) : Number (fun s=>n (k s)) := size (arg K 0)
def hCode (K : Routine k) : Number (fun s=>height (k s)) := size (arg K 1)
def zCode (K : Routine k) : Number (fun s=>z (k s)) := size (arg (arg K 2) 0)
def dataCode (K : Routine k) : Routine (fun s=>data (k s)) := arg (arg K 2) 1
def guessCode (K : Routine k) : Routine (fun s=>guess (k s)) := arg (arg K 2) 2
def countCode (K : Routine k) : Number (fun s=>count (k s)) := times (nCode K) (times (nCode K) (nCode K))
def quotaCode (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) :
    Number (fun s=>quota (k s) (i s) (p s) (q s)) :=
  let z := zCode K
  CoverGuess.valueCode (nCode K) (guessCode K) (plus (times (plus (times I z) P) z) Q)
noncomputable def flagCode (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) (T : Number t) :
    Truth (fun s=>flag (k s) (i s) (p s) (q s) (t s)) :=
  TourPool.flagCode (nCode K) (zCode K) (hCode K) I P Q (dataCode K) T
noncomputable def sizeCode (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) :
    Number (fun s=>sizeOf (k s) (i s) (p s) (q s)) := by
  apply (number (flagCode (lift K) (lift I) (lift P) (lift Q) (headIndex b)) (countCode K)).convert
  intro s;simp only [sizeOf,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def idsCode (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) :
    Routine (fun s=>ids (k s) (i s) (p s) (q s)) := by
  apply (collect (flagCode (lift K) (lift I) (lift P) (lift Q) (headIndex b)) (countCode K)).convert
  intro s;simp only [ids,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def unitCode (alu : BinaryMagnitude.Sound) (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) :
    Number (fun s=>unit (k s) (i s) (p s) (q s)) := BlockDigits.widthCode alu (sizeCode K I P Q) (quotaCode K I P Q)
noncomputable def offsetCode (alu : BinaryMagnitude.Sound) (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) :
    Number (fun s=>offsetAt (k s) (i s) (p s) (q s)) :=
  sumCode (f:=fun s j=>unit (k s) j (p s) (q s)) I (unitCode alu (lift K) (headIndex b) (lift P) (lift Q))
noncomputable def widthCode (alu : BinaryMagnitude.Sound) : WidthCode width :=
  fun K P Q=>offsetCode alu K (plus (hCode K) (constant 1)) P Q
noncomputable def wireCode (alu : BinaryMagnitude.Sound) : WidthCode wire :=
  fun K P Q=>TourWires.cellCode (widthCode alu) K (zCode K) P Q
noncomputable def innerCode (alu : BinaryMagnitude.Sound) (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) (W : Routine w) :
    Routine (fun s=>inner (k s) (i s) (p s) (q s) (w s)) := BlockDigits.sliceCode W (offsetCode alu K I P Q) (unitCode alu K I P Q)
noncomputable def bitmapCode (alu : BinaryMagnitude.Sound) (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) (W : Routine w) :
    Routine (fun s=>bitmap (k s) (i s) (p s) (q s) (w s)) := three (UnrankWord.decoder alu) (sizeCode K I P Q) (quotaCode K I P Q) (innerCode alu K I P Q W)
noncomputable def pickedCode (alu : BinaryMagnitude.Sound) (K : Routine k) (I : Number i) (P : Number p) (Q : Number q) (W : Routine w) (T : Number t) :
    Truth (fun s=>picked (k s) (i s) (p s) (q s) (w s) (t s)) := by
  let j := headIndex b
  let loc := size (selectWord (lift (idsCode K I P Q)) j)
  let test := conj (get (lift (bitmapCode alu K I P Q W)) j) (eqTest loc (lift T))
  apply (any test (sizeCode K I P Q)).convert
  intro s;simp only [picked,Fin.tail_cons,Fin.cons_zero,lengthNat];rfl

@[simp] theorem nKey (n h z : ℕ) (d w : List Bool) : TourFields.n (key n h z d w)=n := by simp [TourFields.n,key]
@[simp] theorem hKey (n h z : ℕ) (d w : List Bool) : height (key n h z d w)=h := by simp [height,key]
@[simp] theorem zKey (n h z : ℕ) (d w : List Bool) : TourFields.z (key n h z d w)=z := by simp [TourFields.z,key]
@[simp] theorem dKey (n h z : ℕ) (d w : List Bool) : data (key n h z d w)=d := by simp [data,key]
@[simp] theorem gKey (n h z : ℕ) (d w : List Bool) : guess (key n h z d w)=w := by simp [guess,key]

def choices (k : List Bool) (i p q : ℕ) := members (count k) (flag k i p q)

theorem sizeEq (k : List Bool) (i p q : ℕ) : sizeOf k i p q=(choices k i p q).card := cardinal ..

theorem positions (k : List Bool) (i p q : ℕ) (w : List Bool) (t : ℕ) :
    picked k i p q w t=true ↔ ∃j : Fin (sizeOf k i p q),
      j∈BlockChoice.take (sizeOf k i p q) (quota k i p q) (inner k i p q w) ∧
        ((choices k i p q).orderEmbOfFin (sizeEq ..).symm j).val=t := by
  simp only [picked,decide_eq_true_eq,tallyPos,Bool.and_eq_true]
  apply exists_congr
  intro j
  have id : (entry (ids k i p q) j.val).length=((choices k i p q).orderEmbOfFin (sizeEq ..).symm j).val := by
    let v : Fin (choices k i p q).card := j.cast (sizeEq ..)
    have eq := lookup (count k) (flag k i p q) v
    change (entry (ids k i p q) j.val).length=_
    exact (congrArg List.length eq).trans (lengthNat _)
  rw [id]
  apply and_congr_left'
  exact (CoverPiece.memRead (bitmap k i p q w) j).symm

end Ssc.TourFields


