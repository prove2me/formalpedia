-- Prove2me | Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:21:42.660904+00:00
-- url     : https://prove2.me/theorems/a24e3c10-169d-4f6e-9d51-fdfb92936051
-- title:
--   Small Descent H1 Surjective
-- statement:
--   Definitions and structural lemmas for Small Descent H1 Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
namespace GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
def IsLoc {T L : Thick κ s} (ι : T ⟶ L) (x : T.B) : Prop :=
  IsUnit (ι.φ x) ∧ (∀ c : L.B, ∃ (n : T.B) (N : ℕ), c * ι.φ x ^ N = ι.φ n) ∧
    (∀ n : T.B, ι.φ n = 0 → ∃ M : ℕ, x ^ M * n = 0) ∧
    ∀ (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ x) → ∃ ψ : L ⟶ S, ι ≫ ψ = a
def Gen {B : Type} [CommRing B] {ι : Type} [Fintype ι] (b : ι → B) : Prop :=
  ∀ N : ℕ, ∃ r : ι → B, ∑ i, r i * b i ^ N = 1
section Cover
variable {K : Type} {U : K → X.Opens}
end Cover
end GlobalTheory.Cris.SmallDescent


