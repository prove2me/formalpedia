-- Prove2me | Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:58:50.220484+00:00
-- url     : https://prove2.me/theorems/16b39d90-8b9a-4a87-a952-45b0e1bff9b5
-- title:
--   Algebraic Element Homog Relation
-- statement:
--   Definitions and structural lemmas for Algebraic Element Homog Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
def evalAt (w : (Σ k, ι k) → ℂ) : MRing ι →+* ℂ :=
  (MvPolynomial.eval w).comp (MvPolynomial.map (Int.castRingHom ℂ))
end GlobalTheory.CompanionTheory.Ar.AlgPoly


