-- Prove2me | Definitions.hex_71.hex_ca.Def_SscExtension
-- name    : SscExtension
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:53.402894+00:00
-- url     : https://prove2.me/theorems/71cab99e-7ea5-514f-8a82-d8c4785d1507
-- title:
--   Scalar precision rings and binary-coordinate interpolation points
-- statement:
--   Positive precision p+1 gives the coefficient ring modulo 2^(p+1). Binary polynomials lift coefficientwise to that ring and define points in the monic polynomial quotient.

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic

namespace Ssc.D1

/-- Positive precision is indexed from one. -/
abbrev Scalars (p : ℕ) := ZMod (2^(p+1))

def reduction (p : ℕ) : Scalars p →+* ZMod 2 :=
  ZMod.castHom (dvd_pow (dvd_refl 2) (Nat.succ_ne_zero p)) (ZMod 2)

abbrev Extension (f : Polynomial ℤ) (p : ℕ) :=
  AdjoinRoot (f.map (Int.castRingHom (Scalars p)))

abbrev TruncatedExtension (f : Polynomial ℤ) (p ell : ℕ) :=
  AdjoinRoot ((Polynomial.X : Polynomial (Extension f p))^ell)

abbrev CoefficientTower {R : Type} [CommRing R] (f : Polynomial R) (ell : ℕ) :=
  AdjoinRoot ((Polynomial.X : Polynomial (AdjoinRoot f))^ell)

/-- Reduce an element of the two-level coefficient ring along a scalar homomorphism.
Both quotient variables are fixed; the same integer polynomial can be used at every precision. -/
noncomputable def mapTower {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
    (f : Polynomial R) (g : Polynomial S) (eqn : f.map h=g) (ell : ℕ) :
    CoefficientTower f ell →+* CoefficientTower g ell :=
  let inner := AdjoinRoot.map h f g (eqn ▸ dvd_refl _)
  AdjoinRoot.map inner (Polynomial.X^ell) (Polynomial.X^ell) (by simp)

/-- Coefficient of the outer power V^j and inner power U^i in the canonical representative. -/
noncomputable def towerCoordinate {R : Type} [CommRing R] {f : Polynomial R}
    (mon : f.Monic) (ell : ℕ) (x : CoefficientTower f ell) (j i : ℕ) : R :=
  ((AdjoinRoot.modByMonicHom mon)
    (((AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow ell)) x).coeff j)).coeff i

/-- Assemble the normal polynomial representative from its power-basis coordinates. -/
noncomputable def fromCoordinates {R : Type} [CommRing R] {g : Polynomial R}
    (mon : g.Monic) (coords : ℕ → R) : AdjoinRoot g :=
  (AdjoinRoot.powerBasisAux' mon).repr.symm
    (Finsupp.equivFunOnFinite.symm (fun i : Fin g.natDegree => coords i.val))

/-- Entrywise integer lift frozen at the precision at which a tensor is created. -/
noncomputable def canonicalIntegerLift {f : Polynomial ℤ} (mon : f.Monic) (ell p : ℕ)
    (x : TruncatedExtension f p ell) : CoefficientTower f ell :=
  fromCoordinates (Polynomial.monic_X_pow ell) (fun j => fromCoordinates mon (fun i =>
    ((towerCoordinate (mon.map (Int.castRingHom (Scalars p))) ell x j i).val : ℤ)))

/-- Send coefficients to the scalar extension and reduce the outer variable modulo V^ell. -/
noncomputable def intoTower {R : Type} [CommRing R] (f : Polynomial R) (ell : ℕ) :
    Polynomial R →+* CoefficientTower f ell :=
  (AdjoinRoot.mk (Polynomial.X^ell)).comp (Polynomial.mapRingHom (AdjoinRoot.of f))

/-- Read the constant scalar coordinate of the j-th outer coefficient in its canonical
representative. These are the base coordinates returned after contracting lifted input. -/
noncomputable def baseCoordinate {R : Type} [CommRing R] {f : Polynomial R}
    (mon : f.Monic) (ell : ℕ) (x : CoefficientTower f ell) (j : ℕ) : R :=
  ((AdjoinRoot.modByMonicHom mon)
    (((AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow ell)) x).coeff j)).coeff 0

/-- Lift each binary coefficient to its integer representative in the requested ring. -/
noncomputable def liftBinary (R : Type) [CommRing R] (b : Polynomial (ZMod 2)) : Polynomial R :=
  b.support.sum (fun i => Polynomial.monomial i ((b.coeff i).val:R))

/-- Binary-coordinate interpolation points with e coefficients in ascending degree order. -/
noncomputable def binaryPoint {R : Type} [CommRing R] {e : ℕ} (word : Fin e → Bool) : Polynomial R :=
  Finset.univ.sum (fun i => Polynomial.monomial i.val (if word i then 1 else 0))

end Ssc.D1


