-- Prove2me | Definitions.hex_a6.hex_63.Def_FrozenGapCommutator
-- name    : FrozenGapCommutator
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-29T21:15:21.080105+00:00
-- url     : https://prove2.me/theorems/a663d796-4abb-5bc2-9774-9c6372e8f174
-- title:
--   Affine data of words in the strict frozen-gap maps
-- statement:
--   The strict frozen-gap letters $F_1(x)=(2187x+189)/2048$ and $F_2(x)=(59049x+5103)/65536$; for a word $w$ (letters applied left to right) the data $(K_w,p_w,N_w)$ with $F_w(x)=(3^{p_w}x+N_w)/2^{K_w}$, the commutator numerator $J(X,Y)=N_{XY}-N_{YX}$, and the predicate that the lap of $w$ is the identity modulo $m$ ($m\mid N_w$ and $2^{K_w}\equiv 3^{p_w}\pmod m$).
-- source:
--   Strict frozen-gap Collatz cycles: rotation-exchange commutator obstruction (collatz-frontier, 2026).

import Mathlib

namespace StrictCommutator

abbrev Word := List Bool

/-- The affine data of a chronological word:
   its powers of 2 and 3, and its natural-number intercept. -/
structure AffineData where
  k : ℕ
  p : ℕ
  n : ℕ
  deriving DecidableEq, Repr

/-- true is letter 2; false is letter 1. -/
def letterData (b : Bool) : AffineData :=
  if b then ⟨16, 10, 5103⟩ else ⟨11, 7, 189⟩

/-- Append affine data: first apply a, then apply b. -/
def appendData (a b : AffineData) : AffineData :=
  ⟨a.k + b.k, a.p + b.p, 3 ^ b.p * a.n + 2 ^ a.k * b.n⟩

/-- Recursive left-to-right word composition. -/
def wordData : Word → AffineData
  | [] => ⟨0, 0, 0⟩
  | b :: w => appendData (letterData b) (wordData w)

def clockK (w : Word) : ℕ := (wordData w).k
def clockP (w : Word) : ℕ := (wordData w).p
def numerator (w : Word) : ℕ := (wordData w).n

/-- The signed commutator of the two possible middle orders. -/
def commutator (x y : Word) : ℤ :=
  (numerator (x ++ y) : ℤ) - (numerator (y ++ x) : ℤ)

/-- The precise meaning of the lap being the identity modulo m:
   its affine numerator vanishes and its slope has equal numerator
   and denominator modulo m. If m is coprime to 6, the denominator
   2^K is a unit modulo m. -/
def LapIdentityMod (m : ℕ) (w : Word) : Prop :=
  m ∣ numerator w ∧ Nat.ModEq m (2 ^ clockK w) (3 ^ clockP w)

end StrictCommutator


