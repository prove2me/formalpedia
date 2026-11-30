-- Prove2me | Definitions.hex_42.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaExpansionRestriction
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_DeltaExpansionRestriction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:07:43.306261+00:00
-- url     : https://prove2.me/theorems/42a04cea-d4a0-52cd-8e86-d69db84ac582
-- title:
--   Delta Expansion Restriction
-- statement:
--   Definitions and structural lemmas for Delta Expansion Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DeltaExpansionRestriction.lean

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
namespace GlobalTheory.CompanionTheory.Ar.Coc
section Ring
variable (B : Type) [CommRing B] (p : ℕ)
variable {B p}
end Ring
section Test
variable {X0 : Scheme.{0}} (G : Over X0) [GrpObj G] {k : Type} [Field k] (x : Sp k ⟶ X0)
variable {B : Type} [CommRing B] [Algebra k B]
end Test
end GlobalTheory.CompanionTheory.Ar.Coc


