-- Prove2me | Definitions.hex_7c.hex_21.Def_SscRingCode
-- name    : SscRingCode
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:35.679878+00:00
-- url     : https://prove2.me/theorems/7c21a82f-9e6c-5aa8-b1e8-3a1c0bd8e1ac
-- title:
--   Executable arithmetic on dense monic-quotient representatives
-- statement:
--   The same fixed-array Horner routine implements arithmetic first in the binary extension and then in its truncated polynomial extension. Normal coordinates supply the representation used by the recursive contractions.

import Definitions.hex_f0.hex_38.Def_SscCallRecovery
import Mathlib.Data.Vector.Basic

namespace Ssc.D1

/-- Arithmetic on a fixed representation. Zero, addition, subtraction and multiplication
are the only scalar operations used by the monic polynomial algorithm. -/
structure RingCode (X : Type) where
  zero : X
  add : X → X → X
  sub : X → X → X
  mul : X → X → X

namespace RingCode

def Correct {X R : Type} [CommRing R] (ops : RingCode X) (read : X → R) : Prop :=
  read ops.zero=0 ∧ (∀ x y, read (ops.add x y)=read x+read y) ∧
  (∀ x y, read (ops.sub x y)=read x-read y) ∧ ∀ x y, read (ops.mul x y)=read x*read y

/-- Multiply a representative by the quotient generator, reducing the single overflow
coefficient by the monic relation. The input vector omits the leading coefficient one. -/
def shift {X : Type} {d : ℕ} (ops : RingCode X) (low v : Vector X (d+1)) : Vector X (d+1) :=
  Vector.ofFn (fun i => ops.sub (Fin.cases ops.zero (fun j => v.get j.castSucc) i)
    (ops.mul (v.get (Fin.last d)) (low.get i)))

/-- Horner multiplication of fixed-length representatives. Each fold step materializes
the next array from the preceding one, so it can be used for either quotient variable. -/
def product {X : Type} {d : ℕ} (ops : RingCode X) (low x y : Vector X (d+1)) : Vector X (d+1) :=
  y.toList.foldr (fun b acc =>
    let shifted := ops.shift low acc
    Vector.ofFn (fun i => ops.add (ops.mul b (x.get i)) (shifted.get i))) (Vector.replicate (d+1) ops.zero)

def quotient {X : Type} {d : ℕ} (ops : RingCode X) (low : Vector X (d+1)) : RingCode (Vector X (d+1)) :=
  ⟨Vector.replicate (d+1) ops.zero,fun x y => Vector.ofFn (fun i => ops.add (x.get i) (y.get i)),
    fun x y => Vector.ofFn (fun i => ops.sub (x.get i) (y.get i)),ops.product low⟩

def evaluate {X R : Type} [CommRing R] {n : ℕ} (read : X → R) (u : R) (v : Vector X n) : R :=
  ∑ i : Fin n, read (v.get i)*u^i.val

def residues (p : ℕ) : RingCode (ZMod (2^p)) := ⟨0,(·+·),(·-·),(·*·)⟩

/-- Two dense layers over the original residue ring. The outer modulus is the pure power
V^(t+1), so all of its lower coefficients are zero arrays. -/
def tower {d t : ℕ} (p : ℕ) (low : Vector (ZMod (2^p)) (d+1)) :
    RingCode (Vector (Vector (ZMod (2^p)) (d+1)) (t+1)) :=
  let inner := (residues p).quotient low
  inner.quotient (Vector.replicate (t+1) inner.zero)

/-- Interpret a dense truncated-tower element using the two quotient generators. -/
noncomputable def decodeTower {d t : ℕ} (f : Polynomial ℤ) (p : ℕ)
    (xs : Vector (Vector (ZMod (2^p)) (d+1)) (t+1)) : modularTower f (t+1) p :=
  let m := integralModulus f (ZMod (2^p))
  let v := (Polynomial.X : Polynomial (AdjoinRoot m))^(t+1)
  evaluate (fun row => AdjoinRoot.of v (evaluate (AdjoinRoot.of m) (AdjoinRoot.root m) row)) (AdjoinRoot.root v) xs

/-- Encode the standard representative, in outer-coordinate/inner-coordinate order. -/
noncomputable def encodeTower (d t : ℕ) {f : Polynomial ℤ} (mon : f.Monic) (p : ℕ)
    (x : modularTower f (t+1) p) : Vector (Vector (ZMod (2^p)) (d+1)) (t+1) :=
  Vector.ofFn (fun j => Vector.ofFn (fun i => towerCoordinate (mon.map _) (t+1) x j.val i.val))

end RingCode
end Ssc.D1


