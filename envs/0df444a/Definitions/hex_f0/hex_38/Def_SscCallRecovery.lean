-- Prove2me | Definitions.hex_f0.hex_38.Def_SscCallRecovery
-- name    : SscCallRecovery
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:21.503742+00:00
-- url     : https://prove2.me/theorems/f038193d-dcf9-5ddc-97dd-5c6c90773c33
-- title:
--   Finite-ring Taylor data for one contraction call
-- statement:
--   The same integral modulus defines the dyadically integral, rational, and finite-precision coefficient towers. The coordinate reader accepts Taylor polynomials in the different residue rings associated to each active node.

import Definitions.hex_20.hex_49.Def_SscTowerJets
import Definitions.hex_92.hex_ea.Def_SscResidues
import Definitions.hex_8b.hex_82.Def_SscGridKernel

namespace Ssc.D1

noncomputable abbrev integralModulus (f : Polynomial ℤ) (R : Type) [CommRing R] := f.map (Int.castRingHom R)
abbrev integralTower (f : Polynomial ℤ) (ell : ℕ) := CoefficientTower (integralModulus f dyadicIntegers) ell
abbrev rationalTower (f : Polynomial ℤ) (ell : ℕ) := CoefficientTower (integralModulus f ℚ) ell
abbrev modularTower (f : Polynomial ℤ) (ell bits : ℕ) :=
  CoefficientTower (integralModulus f (ZMod (2^bits))) ell

/-- Change precision or base field while fixing both formal variables and the integer modulus. -/
noncomputable def towerTransfer {R S : Type} [CommRing R] [CommRing S]
    (h : R →+* S) (f : Polynomial ℤ) (ell : ℕ) :
    CoefficientTower (integralModulus f R) ell →+* CoefficientTower (integralModulus f S) ell :=
  mapTower h _ _ (by ext n; simp [integralModulus]) ell

/-- The scalar data read at a given coordinate after finite-ring interpolation at each node. -/
noncomputable def readJetResidues {a : ℕ} (u M p ell : ℕ) {f : Polynomial ℤ} (mon : f.Monic)
    (jets : ∀ t : Grid a, Polynomial (modularTower f ell (nodePrecision u M p t)))
    (j i : ℕ) (t : Grid a) (k : ℕ) : ZMod (2^nodePrecision u M p t) :=
  towerCoordinate (mon.map _) ell ((jets t).coeff k) j i

/-- Binary power-basis interpolation point in the finite ring of the current node. -/
noncomputable def samplePoint {e : ℕ} (f : Polynomial ℤ) (ell bits : ℕ)
    (word : Fin e → Bool) : modularTower f ell bits :=
  AdjoinRoot.of (Polynomial.X^ell) (AdjoinRoot.mk (integralModulus f (ZMod (2^bits)))
    (binaryPoint word))

/-- Ordinary interpolation of the supplied evaluations in a single node's finite ring. -/
noncomputable def sampleInterpolant {e : ℕ} (words : Finset (Fin e → Bool)) (f : Polynomial ℤ)
    (ell bits : ℕ) (values : modularTower f ell bits → modularTower f ell bits) :
    Polynomial (modularTower f ell bits) := by
  classical
  exact fromJets (words.image (samplePoint f ell bits)) (fun _ => 1)
    (fun z => Polynomial.C (values z))

end Ssc.D1


