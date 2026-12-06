-- Prove2me | Definitions.hex_20.hex_cd.Def_SscRationalResidueMachine
-- name    : SscRationalResidueMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:44.168686+00:00
-- url     : https://prove2.me/theorems/20cdcd14-5249-5975-bf3d-6118b83fd76b
-- title:
--   Modular reduction of exact rational values
-- statement:
--   Uses Newton inversion in a power-of-two modulus on a reduced odd denominator and returns the encoded residue.

import Definitions.hex_6b.hex_e1.Def_SscBinaryRat
import Definitions.hex_00.hex_70.Def_SscWordFold
import Definitions.hex_92.hex_ea.Def_SscResidues

namespace Ssc.D1.ResidueFunction

open WordCode WordCode.WordFunction BinaryMagnitude

abbrev write (p : ℕ) := (TapeCodec.residue p).write

theorem operation (sound : Sound) (p : ℕ) (op : WordRing.Op) (x y : ZMod (2^p)) :
    applyWord op p (write p x) (write p y)=write p (WordRing.act (RingCode.residues p) op x y) := by
  rw [computed sound,valueEncoding,valueEncoding,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

def newton {R : Type} [CommRing R] (x : R) : ℕ→R
  | 0 => 1
  | n+1 => let v:=newton x n; v*(2-x*v)

theorem error {R : Type} [CommRing R] (x : R) (k : ℕ) : 1-x*newton x k=(1-x)^(2^k) := by
  induction k with
  | zero => simp [newton]
  | succ k ih =>
    rw [pow_succ (2:ℕ),pow_mul,←ih,newton]; ring

theorem inverse (p d : ℕ) (odd : Odd d) : newton (d:ZMod (2^p)) p=(d:ZMod (2^p))⁻¹ := by
  let R := ZMod (2^p)
  let x : R := d
  obtain ⟨k,hk⟩ := odd
  have e : (1:R)-x=2*(-(k:R)) := by
    change (1:ZMod (2^p))-(d:ZMod (2^p))=2*(-(k:ZMod (2^p)))
    rw [hk,Nat.cast_add,Nat.cast_mul]; norm_num1; ring
  have z : (2:R)^p=0 := by
    calc
      _=((2^p:ℕ):ZMod (2^p)) := (Nat.cast_pow 2 p).symm
      _=_ := ZMod.natCast_self _
  have le := (Nat.lt_two_pow_self (n:=p)).le
  have sol := error x p
  rw [e,mul_pow,pow_eq_zero_of_le le z,zero_mul] at sol
  have h : x*newton x p=1 := (sub_eq_zero.mp sol).symm
  have unit := isUnit_iff_exists_inv.mpr ⟨newton x p,h⟩
  calc
    newton x p = newton x p*(x*x⁻¹) := by rw [ZMod.mul_inv_of_unit _ unit,mul_one]
    _ = x⁻¹ := by rw [←mul_assoc,mul_comm (newton x p),h,one_mul]

variable {n : ℕ} {p : Store n→ℕ} {q : Store n→ℚ}
abbrev Encoded (p : Store n→ℕ) (f : (s : Store n)→ZMod (2^(p s))) := Routine (fun s=>write (p s) (f s))

def alu (sound : Sound) (op : WordRing.Op) (P : Number p) {f g : (s : Store n)→ZMod (2^(p s))}
    (F : Encoded p f) (G : Encoded p g) : Encoded p (fun s=>WordRing.act (RingCode.residues (p s)) op (f s) (g s)) :=
  (calculate op P F G).convert (fun s=>operation sound _ _ _ _)

def number {a : Store n→ℕ} (P : Number p) (A : BinaryNat.Realizes a) : Encoded p (fun s=>(a s:ZMod (2^(p s)))) :=
  (pad A P).convert (fun s=>by rw [padEncoding]; simp [write])

def integer (sound : Sound) {z : Store n→ℤ} (P : Number p) (Z : BinaryInt.Parts z) :
    Encoded p (fun s=>(z s:ZMod (2^(p s)))) :=
  (alu sound .sub P (number P Z.positive) (number P Z.negative)).convert (fun s=>by
    apply congrArg (write (p s))
    change ((z s).toNat:ZMod (2^(p s)))-((-z s).toNat:ZMod (2^(p s)))=_
    simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (fun a : ℤ=>(a:ZMod (2^(p s)))) (Int.toNat_sub_toNat_neg (z s)))

def inverseWord (p : ℕ) (x : List Bool) :=
  write p (newton (bitsValue x:ZMod (2^p)) p)

def iteration (p : ℕ) (x acc : List Bool) :=
  applyWord .mul p acc (applyWord .sub p (WordChunk.padded p [false,true]) (applyWord .mul p x acc))

theorem iterationRun (sound : Sound) (p : ℕ) (x : List Bool) (z : ZMod (2^p)) :
    iteration p x (write p z)=write p (z*(2-(bitsValue x:ZMod (2^p))*z)) := by
  rw [iteration,computed sound .mul p x,valueEncoding,ZMod.natCast_zmod_val,padEncoding]
  change applyWord .mul p (write p z) (applyWord .sub p (write p 2) (write p ((bitsValue x:ZMod (2^p))*z)))=_
  rw [operation sound,operation sound]; rfl

def invert (sound : Sound) {x : Store n→List Bool} (P : Number p) (X : Routine x) :
    Routine (fun s=>inverseWord (p s) (x s)) := by
  let prec := lift (lift P)
  let idxAcc := argument (1:Fin (n+2))
  let operand := lift (lift X)
  let two := pad (literal [false,true]) prec
  let step := calculate .mul prec idxAcc (calculate .sub prec two (calculate .mul prec operand idxAcc))
  let seed := pad (literal [true]) P
  apply (WordFold.routine step seed P P).convert
  intro s
  let u := fun i=>write (p s) (newton (bitsValue (x s):ZMod (2^(p s))) i)
  have init : WordChunk.padded (p s) [true]=u 0 := by rw [padEncoding,show bitsValue [true]=1 from rfl]; simp [u,newton,write]
  rw [init]
  apply WordFold.trace (u:=u)
  · intro i hi
    change iteration (p s) (x s) (u i)=u (i+1)
    exact iterationRun sound _ _ _
  · intro i hi; simp [u,write,TapeCodec.residue]

def reduce (sound : Sound) (P : Number p) (Q : BinaryRat.Parts q) :
    Routine (fun s=>write (p s) (((q s).num:ZMod (2^(p s)))*newton ((q s).den:ZMod (2^(p s))) (p s))) := by
  let d := number P Q.denominator
  let inv := (invert sound P d).convert (fun s=>by
    change write (p s) (newton (bitsValue (write (p s) ((q s).den:ZMod (2^(p s)))):ZMod (2^(p s))) (p s))=write (p s) (newton ((q s).den:ZMod (2^(p s))) (p s))
    rw [valueEncoding,ZMod.natCast_zmod_val])
  exact alu sound .mul P (integer sound P Q.numerator) inv

theorem reduction (p : ℕ) (q : ℚ) (odd : Odd q.den) :
    (q.num:ZMod (2^p))*newton (q.den:ZMod (2^p)) p=rationalResidue p q := by
  rw [inverse _ _ odd]; rfl

end Ssc.D1.ResidueFunction


