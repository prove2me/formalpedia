-- Prove2me | Definitions.hex_eb.hex_52.Def_SscModulusSearch
-- name    : SscModulusSearch
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:13.682306+00:00
-- url     : https://prove2.me/theorems/eb520c5c-997d-5ef5-a9f4-51cd592a9a25
-- title:
--   Constructing the extension modulus from binary coefficients
-- statement:
--   Search monic binary polynomials in deterministic word order and test every possible nontrivial split of their degrees by coefficient convolution.

import Definitions.hex_5b.hex_6e.Def_SscRingInverse
import Mathlib.Algebra.Polynomial.Coeff

namespace Ssc.D1

/-- The implicit leading coefficient is one. All smaller coefficients come from the word. -/
def monicDigit {R : Type} [Zero R] [One R] {n : ℕ} (w : Fin n → Bool) (i : ℕ) : R :=
  if h : i<n then (if w ⟨i,h⟩ then 1 else 0) else (if i=n then 1 else 0)

noncomputable def wordPolynomial {R : Type} [CommRing R] {n : ℕ} (w : Fin n → Bool) : Polynomial R :=
  Polynomial.X^n + binaryPoint w

/-- Compare a monic binary word with the coefficientwise product of two proposed factors. -/
def factorMatch {l r n : ℕ} (v : Fin l → Bool) (u : Fin r → Bool) (w : Fin n → Bool) : Bool :=
  (List.range (n+1)).all (fun i => decide (monicDigit (R:=ZMod 2) w i =
    (Finset.antidiagonal i).sum (fun k => monicDigit v k.1 * monicDigit u k.2)))

/-- At a split i+(n-i), exactly 2^n ordered pairs of monic words are searched. The two
factors both have positive degree. -/
def hasWordFactor {n : ℕ} (w : Fin n → Bool) : Bool :=
  (List.range (n-1)).any (fun k =>
    (RingCode.bitWords (k+1)).any (fun v =>
      (RingCode.bitWords (n-(k+1))).any (fun u => factorMatch v u w)))

def selectModulus (n : ℕ) : Option (Fin n → Bool) :=
  (RingCode.bitWords n).find? (fun w => !(hasWordFactor w))

end Ssc.D1


