-- Prove2me | Definitions.hex_8a.hex_67.Def_SscJetTape
-- name    : SscJetTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:28.574261+00:00
-- url     : https://prove2.me/theorems/8a6736a4-9048-58d3-92c7-7c501228d741
-- title:
--   Exact rational coefficient arrays
-- statement:
--   Lengths, indexed lookup with zero padding, and a streamed convolution row on the tape.

import Definitions.hex_1b.hex_b8.Def_SscGridConstruction
import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery
import Definitions.hex_0f.hex_bd.Def_SscFractionSize

namespace Ssc.D1.JetTape

open WordCode WordFunction WordRecords

def array := CoefficientList.table BinaryRat.write
def length := CoefficientList.width
def cell (raw : List Bool) (j : ℕ) := BinaryRat.value (CoefficientList.field raw j)
def get (xs : List ℚ) (j : ℕ) := xs[j]?.getD 0

theorem cellAt (xs : List ℚ) (j : ℕ) : cell (array xs) j=get xs j := by
  rw [cell,array,CoefficientList.fieldTable,get]
  cases xs[j]? <;> simp [show BinaryRat.value []=0 from rfl]

theorem arrayLength (xs : List ℚ) : length (array xs)=xs.length := CoefficientList.widthTable _ _

variable {n : ℕ} {x y : Store n→List Bool} {i len : Store n→ℕ}

noncomputable def readCell (sound : BinaryMagnitude.Sound) (X : Routine x) (I : Number i) :
    BinaryRat.Parts (fun s=>cell (x s) (i s)) := BinaryRat.parse sound (selectWord (tailWords X) I)

def liftRat {f : Store n→ℚ} (F : BinaryRat.Parts f) : BinaryRat.Parts (fun s : Store (n+1)=>f (Fin.tail s)) :=
  ⟨⟨lift F.numerator.positive,lift F.numerator.negative⟩,lift F.denominator⟩

noncomputable def make {f : Store (n+1)→ℚ} (F : BinaryRat.Parts f) (D : Number len) :
    Routine (fun s=>CoefficientList.emit (len s) (fun i=>BinaryRat.write (f (Fin.cons (natWord i) s)))) :=
  @framedWord n (fun s=>natWord (len s))
    (fun s=>arrayWords (len s) (fun j=>BinaryRat.write (f (Fin.cons (natWord j) s)))) D
    (writeArray (f:=fun t=>BinaryRat.write (f t)) F.word D)

def predecessor (s : List Bool) (j : ℕ) := if j=0 then 0 else cell s (j-1)

noncomputable def prior (sound : BinaryMagnitude.Sound) (X : Routine x) (I : Number i) :
    BinaryRat.Parts (fun s=>predecessor (x s) (i s)) := by
  let q := readCell sound X (CoefficientList.pred I)
  let zero := (BinaryRat.constRat (n:=n) 0).word
  let word := whenTrue (eqTest I (constant 0)) zero q.word
  apply (BinaryRat.parse sound word).convert
  intro s; by_cases h : i s=0 <;> simp [h,predecessor]

theorem addLen (xs ys : List ℚ) : (RationalJet.add xs ys).length=max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [RationalJet.add,RingCode.addCoefficients]
  | cons x xs ih => cases ys with
    | nil => simp [RationalJet.add,RingCode.addCoefficients]
    | cons y ys => change ((x+y)::RationalJet.add xs ys).length=_; simp [ih]

theorem addGet (xs ys : List ℚ) (j : ℕ) : get (RationalJet.add xs ys) j=get xs j+get ys j := by
  induction xs generalizing ys j with
  | nil => simp [RationalJet.add,RingCode.addCoefficients,get]
  | cons x xs ih => cases ys with
    | nil => simp [RationalJet.add,RingCode.addCoefficients,get]
    | cons y ys =>
      cases j with
      | zero => rfl
      | succ j => exact ih ys j

theorem scaleGet (q : ℚ) (xs : List ℚ) (j : ℕ) : get (xs.map (q*·)) j=q*get xs j := by
  simp only [get,List.getElem?_map]; cases xs[j]? <;> simp

def scaledRow (q : ℚ) (raw acc : List Bool) :=
  CoefficientList.emit (max (length raw) (length acc+1)) (fun j=>BinaryRat.write (q*cell raw j+predecessor acc j))

noncomputable def scaled {q : Store n→ℚ} (sound : BinaryMagnitude.Sound) (Q : BinaryRat.Parts q) (X : Routine x) (Y : Routine y) :
    Routine (fun s=>scaledRow (q s) (x s) (y s)) := by
  let j := size (argument (0:Fin (n+1)))
  let val := BinaryRat.add sound (BinaryRat.mul sound (liftRat Q) (readCell sound (lift X) j)) (prior sound (lift Y) j)
  let width := larger (size (firstWord X)) (plus (size (firstWord Y)) (constant 1))
  apply (make val width).convert
  intro s; simp only [scaledRow,Fin.cons_zero,Fin.tail_cons,lengthNat,length,CoefficientList.width]

theorem scaledCorrect (q : ℚ) (ys acc : List ℚ) :
    scaledRow q (array ys) (array acc)=array (RationalJet.add (ys.map (q*·)) (0::acc)) := by
  rw [scaledRow,arrayLength,arrayLength]
  let zs := RationalJet.add (ys.map (q*·)) (0::acc)
  have len : zs.length=max ys.length (acc.length+1) := by simp [zs,addLen]
  rw [←len]
  apply CoefficientList.exactTable
  intro j
  apply congrArg BinaryRat.write
  have val : get zs j.val=zs[j.val] := by simp [get,j.isLt]
  rw [←val]
  rw [show get zs j.val=_ from addGet _ _ j.val,scaleGet,cellAt]
  apply congrArg (q*get ys j.val+·)
  cases h : j.val with
  | zero => simp [predecessor,get]
  | succ v => simp [predecessor,cellAt,get]

end Ssc.D1.JetTape


