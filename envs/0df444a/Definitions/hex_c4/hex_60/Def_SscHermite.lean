-- Prove2me | Definitions.hex_c4.hex_60.Def_SscHermite
-- name    : SscHermite
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:52.762912+00:00
-- url     : https://prove2.me/theorems/c460a24b-5e16-5dad-9138-743b916cb4fd
-- title:
--   Hermite jets, normalized weights and explicit reconstruction
-- statement:
--   Finite geometric inversion of a normalized Hermite weight recovers an ordinary jet at its own node. The formula sums the resulting polynomial terms for arbitrary multiplicities.

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum

namespace Ssc.D1

/-- The modulus of the jet at one interpolation point. -/
noncomputable def jetMod {R : Type} [CommRing R] (t : R) (k : ℕ) : Polynomial R :=
  (Polynomial.X - Polynomial.C t)^k

/-- The normalized product that vanishes at the other nodes with their given multiplicities. -/
noncomputable def hermiteWeight {R : Type} [CommRing R] [DecidableEq R]
    (nodes : Finset R) (order : R → ℕ) (t : R) : Polynomial R :=
  let raw := (nodes.erase t).prod (fun q => jetMod q (order q))
  Polynomial.C (Ring.inverse (raw.eval t)) * raw

/-- Recover from ordinary jet remainders modulo the powers of X-t. The finite geometric
sum inverts the normalized weight modulo the jet at its own node. -/
noncomputable def fromJets {R : Type} [CommRing R] [DecidableEq R]
    (nodes : Finset R) (order : R → ℕ) (jets : R → Polynomial R) : Polynomial R :=
  nodes.sum (fun t =>
    let E := hermiteWeight nodes order t
    let inverseJet := (Finset.range (order t)).sum (fun j => (1-E)^j)
    E * ((jets t * inverseJet).modByMonic (jetMod t (order t))))

/-- Combine the local quotient coefficients after substituting the target into each scaled
coordinate. All multipliers act separately on each scalar coordinate of the coefficient ring. -/
def combineJets {ι R : Type} [CommRing R] (nodes : Finset ι) (order : ι → ℕ)
    (weight argument : ι → R) (coeff : ι → ℕ → R) : R :=
  nodes.sum (fun t => (Finset.range (order t)).sum (fun j => weight t * coeff t j * argument t ^ j))

end Ssc.D1


