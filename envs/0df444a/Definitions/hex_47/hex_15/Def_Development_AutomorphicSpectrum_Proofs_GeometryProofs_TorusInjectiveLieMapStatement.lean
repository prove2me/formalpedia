-- Prove2me | Definitions.hex_47.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveLieMapStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveLieMapStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:48:07.271364+00:00
-- url     : https://prove2.me/theorems/4715a81d-54c0-5307-8698-6ed4d28f9886
-- title:
--   Torus Injective Lie Map Statement
-- statement:
--   Definitions and structural lemmas for Torus Injective Lie Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusInjectiveLieMapStatement.lean

import Mathlib
import Definitions.hex_ec.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusInjectiveLieMap
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar


