-- Prove2me | Definitions.hex_6b.hex_e1.Def_SscBinaryRat
-- name    : SscBinaryRat
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:24.634482+00:00
-- url     : https://prove2.me/theorems/6be1c4a1-4c94-56d6-85f4-72335f15879f
-- title:
--   Reduced rational tape records
-- statement:
--   Divides numerator and denominator by their binary gcd and implements exact rational arithmetic on reduced records.

import Definitions.hex_df.hex_7a.Def_SscBinaryGcd
import Definitions.hex_fd.hex_5a.Def_SscBinaryInt
import Mathlib.Data.Rat.Lemmas

namespace Ssc.D1.BinaryRat

open WordCode WordCode.WordFunction WordCode.WordRecords BinaryMagnitude

def write (q : ℚ) := framed (BinaryInt.write q.num) (BinaryNat.write q.den)
def value (x : List Bool) := mkRat (BinaryInt.value (start x)) (bitsValue (rest x))
@[simp] theorem read (q : ℚ) : value (write q)=q := by
  simp only [value,write,(split ..).1,(split ..).2,BinaryInt.read,BinaryNat.read,Rat.mkRat_self]

structure Parts {n : ℕ} (q : Store n→ℚ) where
  numerator : BinaryInt.Parts (fun s=>(q s).num)
  denominator : BinaryNat.Realizes (fun s=>(q s).den)

variable {n : ℕ} {q h : Store n→ℚ} {z v : Store n→ℤ} {d : Store n→ℕ} {x : Store n→List Bool}

def Parts.word (Q : Parts q) : Routine (fun s=>write (q s)) := framedWord Q.numerator.word Q.denominator

def Parts.convert (Q : Parts q) (eq : ∀s,q s=h s) : Parts h :=
  ⟨Q.numerator.convert (fun s=>by simp only [eq s]), Q.denominator.convert (fun s=>by simp only [eq s])⟩

def constRat (c : ℚ) : Parts (fun _ : Store n=>c) := ⟨BinaryInt.constInt c.num,BinaryNat.constNat c.den⟩

def ofInt (Z : BinaryInt.Parts z) : Parts (fun s=>(z s:ℚ)) :=
  ⟨Z.convert (fun s=>by simp), (BinaryNat.constNat 1).convert (fun s=>by simp)⟩

def chooseInt {p : Store n→Bool} (P : Truth p) (A : BinaryInt.Parts z) (B : BinaryInt.Parts v) :
    BinaryInt.Parts (fun s=>if p s then z s else v s) :=
  ⟨(whenTrue P A.positive B.positive).convert (fun s=>by split <;> simp_all),
    (whenTrue P A.negative B.negative).convert (fun s=>by split <;> simp_all)⟩

theorem mkParts (z : ℤ) (d : ℕ) :
    (mkRat z d).num=(if d=0 then 0 else z/(z.natAbs.gcd d : ℕ)) ∧
    (mkRat z d).den=(if d=0 then 1 else d/(z.natAbs.gcd d)) := by
  by_cases h : d=0 <;> simp [Rat.mkRat_def,h,Rat.num_normalize,Rat.den_normalize]

noncomputable def fraction (sound : Sound) (Z : BinaryInt.Parts z) (D : BinaryNat.Realizes d) :
    Parts (fun s=>mkRat (z s) (d s)) := by
  let g : BinaryNat.Realizes (fun s=>(z s).natAbs.gcd (d s)) :=
    (BinaryGcd.routine sound (BinaryInt.absolute sound Z) D).convert (fun s=>by simp)
  let numerator := BinaryInt.exactQuotient sound Z g (fun s=>Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..))
  let denominator := BinaryNat.quotient sound D g
  let zero := BinaryNat.leTest sound D (BinaryNat.constNat 0)
  apply Parts.mk
  · apply (chooseInt zero (BinaryInt.constInt 0) numerator).convert; intro s
    try dsimp only
    rw [(mkParts ..).1]; simp
  · apply (whenTrue zero (BinaryNat.constNat 1) denominator).convert; intro s
    try dsimp only
    rw [(mkParts ..).2]; by_cases h : d s=0 <;> simp [h]

noncomputable def parse (sound : Sound) (X : Routine x) : Parts (fun s=>value (x s)) :=
  fraction sound (BinaryInt.parse sound (firstWord X)) (BinaryNat.normalize sound (tailWords X))

noncomputable def add (sound : Sound) (Q : Parts q) (H : Parts h) : Parts (fun s=>q s+h s) :=
  (fraction sound (BinaryInt.add sound
    (BinaryInt.mul sound Q.numerator (BinaryInt.ofNat H.denominator))
    (BinaryInt.mul sound H.numerator (BinaryInt.ofNat Q.denominator)))
    (BinaryNat.times sound Q.denominator H.denominator)).convert (fun s=>(Rat.add_def' ..).symm)

def neg (Q : Parts q) : Parts (fun s=>-q s) :=
  ⟨(BinaryInt.neg Q.numerator).convert (fun _=>by simp),Q.denominator.convert (fun _=>by simp)⟩

noncomputable def sub (sound : Sound) (Q : Parts q) (H : Parts h) : Parts (fun s=>q s-h s) :=
  (add sound Q (neg H)).convert (fun _=>by simp [sub_eq_add_neg])

noncomputable def mul (sound : Sound) (Q : Parts q) (H : Parts h) : Parts (fun s=>q s*h s) :=
  (fraction sound (BinaryInt.mul sound Q.numerator H.numerator)
    (BinaryNat.times sound Q.denominator H.denominator)).convert (fun s=>(Rat.mul_def' ..).symm)

theorem divIntForm (z v : ℤ) :
    mkRat (if (-v).toNat≤0 then z else -z) v.natAbs=Rat.divInt z v := by
  cases v with
  | ofNat k => simp [Rat.divInt]
  | negSucc k => simp [Rat.divInt,Rat.normalize_eq_mkRat]

noncomputable def divInt (sound : Sound) (Z : BinaryInt.Parts z) (V : BinaryInt.Parts v) :
    Parts (fun s=>Rat.divInt (z s) (v s)) :=
  (fraction sound (chooseInt (BinaryNat.leTest sound V.negative (BinaryNat.constNat 0)) Z (BinaryInt.neg Z))
    (BinaryInt.absolute sound V)).convert (fun s=>by simpa using divIntForm (z s) (v s))

noncomputable def inv (sound : Sound) (Q : Parts q) : Parts (fun s=>(q s)⁻¹) :=
  (divInt sound (BinaryInt.ofNat Q.denominator) Q.numerator).convert (fun s=>(Rat.inv_def _).symm)

end Ssc.D1.BinaryRat


