-- Prove2me | Definitions.hex_15.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:10:13.522788+00:00
-- url     : https://prove2.me/theorems/1565c0b2-1152-520f-ab5e-e0686c4f7216
-- title:
--   Power Series Expansion In Delta Unique
-- statement:
--   Definitions and structural lemmas for Power Series Expansion In Delta Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PowerSeriesExpansionInDeltaUnique.lean

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Coc.Thick
section Sheaf
variable {Y Z : Scheme.{0}} (π : Y ⟶ Z) {n : ℕ}
end Sheaf
section Basis
end Basis
section Affine
variable {k A J : Type} [CommRing k] [CommRing A] [CommRing J] [Algebra k A] [Algebra k J]
  {I : Type} [Fintype I] (b : Module.Basis I k J)
end Affine
section AffineBase
variable {k J : Type} [CommRing k] [CommRing J] [Algebra k J]
  {I : Type} [Fintype I] (b : Module.Basis I k J)
end AffineBase
section Restrict
end Restrict
section Main
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0) (m : ℕ)
end Main
end GlobalTheory.CompanionTheory.Ar.Coc.Thick


