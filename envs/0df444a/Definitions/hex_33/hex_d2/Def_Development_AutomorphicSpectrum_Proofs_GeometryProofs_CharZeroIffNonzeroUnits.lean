-- Prove2me | Definitions.hex_33.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroIffNonzeroUnits
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroIffNonzeroUnits
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:55.512134+00:00
-- url     : https://prove2.me/theorems/33d2c28f-32e6-5033-98eb-69c3d15c34e3
-- title:
--   Char Zero Iff Nonzero Units
-- statement:
--   Definitions and structural lemmas for Char Zero Iff Nonzero Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CharZeroIffNonzeroUnits.lean

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_50.hex_e0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GenericMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.SncBase.CharTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {q : Cpt ξ}
end GlobalTheory.CompanionTheory.Ar.SncBase.CharTie


