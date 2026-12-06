-- Prove2me | Definitions.hex_68.hex_e7.Def_SscBinaryCompare
-- name    : SscBinaryCompare
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:33.332938+00:00
-- url     : https://prove2.me/theorems/68e74415-ca02-5c3f-ba6c-4075774828ed
-- title:
--   Unsigned comparison of binary words
-- statement:
--   Pads the two input magnitudes, subtracts from a biased operand and reads the resulting comparison bit.

import Definitions.hex_ea.hex_cb.Def_SscBinaryMagnitude

namespace Ssc.D1.BinaryMagnitude

open WordCode WordCode.WordFunction WordCode.WordProcedure

variable {n : ℕ} {x y : Store n→List Bool} {p : Store n→ℕ}

def pad (X : Routine x) (P : Number p) : Routine (fun s=>WordChunk.padded (p s) (x s)) :=
  (two (checked (binary BinaryWord.take)) X P).convert (fun s=>by
    change WordChunk.padded (natWord (p s)).length (x s)=_
    rw [lengthNat])

def skip (X : Routine x) (P : Number p) : Routine (fun s=>(x s).drop (p s)) :=
  (two (checked (binary BinaryWord.drop)) X P).convert (fun s=>by
    change (x s).drop (natWord (p s)).length=_
    rw [lengthNat])

def reverse (X : Routine x) : Routine (fun s=>(x s).reverse) :=
  two (checked (binary BinaryWord.rev)) X (literal [])

def front (X : Routine x) : Truth (fun s=>top (x s)) := pad X (constant 1)

theorem atIndex (xs : List Bool) (j : ℕ) : top (xs.drop j)=(bitsValue xs).testBit j := by
  induction j generalizing xs with
  | zero => simpa using (first xs).symm
  | succ j ih =>
    rw [Nat.testBit_succ,tail,←ih xs.tail]
    cases xs <;> simp

theorem padValue (p : ℕ) (xs : List Bool) (h : bitsValue xs<2^p) :
    bitsValue (WordChunk.padded p xs)=bitsValue xs := by rw [padDigits,ChunkChoice.decode _ _ h]

theorem appendOne (xs : List Bool) : bitsValue (xs++[true])=bitsValue xs+2^xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (if b then 1 else 0)+2*bitsValue (xs++[true])=(if b then 1 else 0)+2*bitsValue xs+2^(xs.length+1)
    rw [ih,pow_succ]; omega

def compareAt (p : ℕ) (x y : List Bool) :=
  top ((applyWord .sub (p+1) (WordChunk.padded p y++[true]) x).drop p)

theorem compareCorrect (sound : Sound) (p : ℕ) (x y : List Bool)
    (hx : bitsValue x<2^p) (hy : bitsValue y<2^p) :
    compareAt p x y=decide (bitsValue x≤bitsValue y) := by
  have extended : bitsValue (WordChunk.padded p y++[true])=bitsValue y+2^p := by
    rw [appendOne,padValue _ _ hy,WordChunk.length]
  have hlt : bitsValue y+2^p<2^(p+1) := by rw [pow_succ]; omega
  rw [compareAt,atIndex,subtraction sound _ _ _ (by rw [extended]; omega) (by rwa [extended]),extended]
  by_cases h : bitsValue x≤bitsValue y
  · rw [decide_eq_true h]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
  · rw [decide_eq_false h,Nat.testBit_lt_two_pow (by omega)]

def atMost (sound : Sound) (X : Routine x) (Y : Routine y) : Truth (fun s=>decide (bitsValue (x s)≤bitsValue (y s))) := by
  let P := larger (size X) (size Y)
  let E := join (pad Y P) (literal [true])
  apply (front (skip (calculate .sub (plus P (constant 1)) E X) P)).convert
  intro s
  apply congrArg (fun b=>[b])
  apply compareCorrect sound
  · exact (WordCounter.below _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  · exact (WordCounter.below _).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right ..))

end Ssc.D1.BinaryMagnitude


