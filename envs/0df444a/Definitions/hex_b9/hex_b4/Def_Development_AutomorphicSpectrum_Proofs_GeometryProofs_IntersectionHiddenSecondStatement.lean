-- Prove2me | Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:20:15.273242+00:00
-- url     : https://prove2.me/theorems/b9b46a97-5d35-5218-995a-af9fd3394ef6
-- title:
--   Intersection Hidden Second Statement
-- statement:
--   Definitions and structural lemmas for Intersection Hidden Second Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionHiddenSecondStatement.lean

import Mathlib
import Definitions.hex_d3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecond
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ


