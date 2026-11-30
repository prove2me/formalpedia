-- Prove2me | Definitions.hex_51.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeIsoCompat
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeIsoCompat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:32:12.155947+00:00
-- url     : https://prove2.me/theorems/5117e588-e877-507a-b2b6-290b5330bc4b
-- title:
--   Lie Model Base Change Iso Compat
-- statement:
--   Definitions and structural lemmas for Lie Model Base Change Iso Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelBaseChangeIsoCompat.lean

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.GMove
section Ring
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
end Ring
section Scheme
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]
end Scheme
section Move
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω] {V : Type} [AddCommGroup V] [Module Ω V]
end Move
end GlobalTheory.CompanionTheory.Ar.GMove


