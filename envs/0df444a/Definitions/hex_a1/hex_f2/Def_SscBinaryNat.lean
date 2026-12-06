-- Prove2me | Definitions.hex_a1.hex_f2.Def_SscBinaryNat
-- name    : SscBinaryNat
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:16.480079+00:00
-- url     : https://prove2.me/theorems/a1f2f106-5bea-56ff-ae4b-6f10f2fd92db
-- title:
--   Canonical binary natural numbers
-- statement:
--   Computes the number of significant bits and normalizes the outputs of arithmetic operations and long division.

import Definitions.hex_00.hex_d3.Def_SscBinaryDivision
import Definitions.hex_a2.hex_16.Def_SscWordSelection
import Definitions.hex_97.hex_35.Def_SscPlacementNumber
import Mathlib.Data.Nat.Size

namespace Ssc.D1.BinaryNat

open WordCode WordCode.WordFunction BinaryMagnitude

def write (x : ℕ) := ChunkChoice.digits x.size x
@[simp] theorem read (x : ℕ) : bitsValue (write x)=x := ChunkChoice.decode _ _ (Nat.lt_size_self x)
@[simp] theorem length (x : ℕ) : (write x).length=x.size := ChunkChoice.width ..
abbrev Realizes {n} (f : Store n→ℕ) := Routine (fun s=>write (f s))

private theorem countLess (n k : ℕ) : ((List.range n).filter (fun j=>decide (j<k))).length=min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : n<k <;> simp [h] <;> omega

variable {n : ℕ} {x y : Store n→List Bool} {a b : Store n→ℕ}

noncomputable def bitLength (sound : Sound) (X : Routine x) : Number (fun s=>(bitsValue (x s)).size) := by
  let i := size (argument (0:Fin (n+1)))
  let marker := join (pad (literal []) i) (literal [true])
  let test := atMost sound marker (lift X)
  apply (WordSelection.count test (size X)).convert
  intro s
  apply congrArg natWord
  change ((List.range (x s).length).filter (fun j=>decide (bitsValue (WordChunk.padded (natWord j).length []++[true])≤bitsValue (x s)))).length=_
  simp only [lengthNat,appendOne,WordChunk.length,padValue _ [] (by change 0<2^_; positivity),show bitsValue []=0 from rfl,Nat.zero_add,←Nat.lt_size]
  rw [countLess,min_eq_right (Nat.size_le.mpr (WordCounter.below _))]

noncomputable def normalize (sound : Sound) (X : Routine x) : Realizes (fun s=>bitsValue (x s)) :=
  (pad X (bitLength sound X)).convert (fun s=>padDigits ..)

def constNat (a : ℕ) : Realizes (fun _ : Store n=>a) := literal (write a)

noncomputable def add (sound : Sound) (X : Routine x) (Y : Routine y) : Realizes (fun s=>bitsValue (x s)+bitsValue (y s)) := by
  let p := plus (larger (size X) (size Y)) (constant 1)
  apply (normalize sound (calculate .add p X Y)).convert
  intro s; apply congrArg write; apply addition sound
  have hx := (WordCounter.below (x s)).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left (x s).length (y s).length))
  have hy := (WordCounter.below (y s)).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (x s).length (y s).length))
  rw [pow_succ]; omega

noncomputable def sub (sound : Sound) (X : Routine x) (Y : Routine y) : Realizes (fun s=>bitsValue (x s)-bitsValue (y s)) := by
  apply (whenTrue (atMost sound Y X) (normalize sound (calculate .sub (size X) X Y)) (constNat 0)).convert
  intro s; by_cases h : bitsValue (y s)≤bitsValue (x s)
  · simp only [h,decide_true,if_true]; exact congrArg write (subtraction sound _ _ _ h (WordCounter.below _))
  · simp only [h,decide_false,Bool.false_eq_true,if_false,Nat.sub_eq_zero_of_le (by omega : bitsValue (x s)≤bitsValue (y s))]

noncomputable def mul (sound : Sound) (X : Routine x) (Y : Routine y) : Realizes (fun s=>bitsValue (x s)*bitsValue (y s)) := by
  apply (normalize sound (calculate .mul (plus (size X) (size Y)) X Y)).convert
  intro s; apply congrArg write; apply product sound
  rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (WordCounter.below _) (WordCounter.below _)

noncomputable def div (sound : Sound) (X : Routine x) (Y : Routine y) : Realizes (fun s=>bitsValue (x s)/bitsValue (y s)) :=
  (normalize sound (firstWord (BinaryDivision.routine sound X Y))).convert (fun s=>congrArg write (BinaryDivision.result sound _ _).1)

noncomputable def mod (sound : Sound) (X : Routine x) (Y : Routine y) : Realizes (fun s=>bitsValue (x s)%bitsValue (y s)) :=
  (normalize sound (tailWords (BinaryDivision.routine sound X Y))).convert (fun s=>congrArg write (BinaryDivision.result sound _ _).2.1)

end Ssc.D1.BinaryNat


