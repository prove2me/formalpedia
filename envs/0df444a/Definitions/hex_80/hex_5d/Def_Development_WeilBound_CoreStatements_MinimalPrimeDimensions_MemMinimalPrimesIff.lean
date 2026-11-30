-- Prove2me | Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
-- name    : Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:41:19.849534+00:00
-- url     : https://prove2.me/theorems/805d120f-b131-5221-834b-deaa1b9fbb38
-- title:
--   Mem Minimal Primes Iff
-- statement:
--   Definitions and structural lemmas for Mem Minimal Primes Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesIff.lean

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
namespace ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
def cone : MvPolynomial (Fin m) R →+* Polynomial A :=
  eval₂Hom (Polynomial.C.comp c) fun k => Polynomial.X * Polynomial.C (t k)
def pr (q : Ideal A) : Ideal (MvPolynomial (Fin m) R) := (q.map Polynomial.C).comap (cone c t)
variable {c t}
instance isPrime_pr (q : Ideal A) [q.IsPrime] : (pr c t q).IsPrime :=
  have : (q.map (Polynomial.C : A →+* Polynomial A)).IsPrime := Ideal.isPrime_map_C_of_isPrime
  Ideal.comap_isPrime _ _
variable {k : Fin m}
end ChowFormHeightComparison₂.CF.A


