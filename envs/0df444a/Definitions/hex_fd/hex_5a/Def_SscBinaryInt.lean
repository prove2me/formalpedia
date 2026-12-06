-- Prove2me | Definitions.hex_fd.hex_5a.Def_SscBinaryInt
-- name    : SscBinaryInt
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:03.662679+00:00
-- url     : https://prove2.me/theorems/fd5a0722-b700-592d-b0ee-17476522e6f4
-- title:
--   Signed integer tape records
-- statement:
--   Uses the positive and negative parts of an integer to implement exact arithmetic and exact signed division.

import Definitions.hex_6d.hex_6c.Def_SscBinaryNaturalOps

namespace Ssc.D1.BinaryInt

open WordCode WordCode.WordFunction WordCode.WordRecords BinaryMagnitude

def write (z : ℤ) := framed (BinaryNat.write z.toNat) (BinaryNat.write (-z).toNat)
def value (x : List Bool) := (bitsValue (start x):ℤ)-(bitsValue (rest x):ℤ)
@[simp] theorem read (z : ℤ) : value (write z)=z := by
  simp only [write,value,(split ..).1,(split ..).2,BinaryNat.read,Int.toNat_sub_toNat_neg]

structure Parts {n : ℕ} (z : Store n→ℤ) where
  positive : BinaryNat.Realizes (fun s=>(z s).toNat)
  negative : BinaryNat.Realizes (fun s=>(-(z s)).toNat)

variable {n : ℕ} {a b : Store n→ℕ} {z u v : Store n→ℤ} {x : Store n→List Bool}

def Parts.word (Z : Parts z) : Routine (fun s=>write (z s)) := framedWord Z.positive Z.negative

def Parts.convert (Z : Parts u) (eq : ∀s,u s=v s) : Parts v :=
  ⟨Z.positive.convert (fun s=>by simp only [eq s]), Z.negative.convert (fun s=>by simp only [eq s])⟩

def constInt (z : ℤ) : Parts (fun _ : Store n=>z) := ⟨BinaryNat.constNat _, BinaryNat.constNat _⟩

def ofNat (A : BinaryNat.Realizes a) : Parts (fun s=>(a s:ℤ)) :=
  ⟨A.convert (fun s=>by simp), (BinaryNat.constNat 0).convert (fun s=>by simp)⟩

noncomputable def balance (sound : Sound) (A : BinaryNat.Realizes a) (B : BinaryNat.Realizes b) :
    Parts (fun s=>(a s:ℤ)-(b s:ℤ)) :=
  ⟨(BinaryNat.minus sound A B).convert (fun s=>by simp),
    (BinaryNat.minus sound B A).convert (fun s=>by simp [neg_sub])⟩

noncomputable def parse (sound : Sound) (X : Routine x) : Parts (fun s=>value (x s)) :=
  balance sound (BinaryNat.normalize sound (firstWord X)) (BinaryNat.normalize sound (tailWords X))

def neg (U : Parts u) : Parts (fun s=>-u s) :=
  ⟨U.negative,U.positive.convert (fun s=>by simp)⟩

noncomputable def add (sound : Sound) (U : Parts u) (V : Parts v) : Parts (fun s=>u s+v s) := by
  let out := balance sound (BinaryNat.plus sound U.positive V.positive) (BinaryNat.plus sound U.negative V.negative)
  apply out.convert; intro s
  push_cast
  have a := Int.toNat_sub_toNat_neg (u s)
  have b := Int.toNat_sub_toNat_neg (v s)
  omega

noncomputable def sub (sound : Sound) (U : Parts u) (V : Parts v) : Parts (fun s=>u s-v s) :=
  (add sound U (neg V)).convert (fun _=>by simp [sub_eq_add_neg])

noncomputable def mul (sound : Sound) (U : Parts u) (V : Parts v) : Parts (fun s=>u s*v s) := by
  let p := BinaryNat.plus sound (BinaryNat.times sound U.positive V.positive) (BinaryNat.times sound U.negative V.negative)
  let m := BinaryNat.plus sound (BinaryNat.times sound U.positive V.negative) (BinaryNat.times sound U.negative V.positive)
  apply (balance sound p m).convert; intro s
  push_cast
  calc
    _=((u s).toNat-((-u s).toNat:ℤ))*((v s).toNat-((-v s).toNat:ℤ)) := by ring
    _=_ := by rw [Int.toNat_sub_toNat_neg,Int.toNat_sub_toNat_neg]

noncomputable def absolute (sound : Sound) (U : Parts u) : BinaryNat.Realizes (fun s=>(u s).natAbs) :=
  (BinaryNat.plus sound U.positive U.negative).convert (fun s=>by
    apply congrArg BinaryNat.write
    cases h : u s <;> simp)

theorem positiveQuotient (z : ℤ) (k : ℕ) : z.toNat/k=(z/(k:ℤ)).toNat := by
  by_cases zero : k=0
  · simp [zero]
  by_cases hz : 0≤z
  · lift z to ℕ using hz
    change z/k=((z:ℤ)/(k:ℤ)).toNat
    rw [←Int.natCast_ediv]; rfl
  · have nonpos : z/(k:ℤ)≤0 := (Int.ediv_neg_of_neg_of_pos (by omega) (by omega)).le
    simp [Int.toNat_of_nonpos (by omega : z≤0),Int.toNat_of_nonpos nonpos]

noncomputable def exactQuotient (sound : Sound) (U : Parts u) (A : BinaryNat.Realizes a)
    (dvd : ∀s,(a s:ℤ)∣u s) : Parts (fun s=>u s/(a s:ℤ)) :=
  ⟨(BinaryNat.quotient sound U.positive A).convert (fun s=>congrArg BinaryNat.write (positiveQuotient ..)),
    (BinaryNat.quotient sound U.negative A).convert (fun s=>by
      apply congrArg BinaryNat.write; dsimp only; rw [positiveQuotient,Int.neg_ediv_of_dvd (dvd s)])⟩

end Ssc.D1.BinaryInt


