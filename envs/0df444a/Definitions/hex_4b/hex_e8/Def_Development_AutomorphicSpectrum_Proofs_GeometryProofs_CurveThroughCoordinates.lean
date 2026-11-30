-- Prove2me | Definitions.hex_4b.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveThroughCoordinates
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveThroughCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:37:38.240033+00:00
-- url     : https://prove2.me/theorems/4be85eca-3a9c-4e4a-bc83-5a2a2e8cee69
-- title:
--   Curve Through Coordinates
-- statement:
--   Definitions and structural lemmas for Curve Through Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CurveThroughCoordinates.lean

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_ef.hex_ea.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CiCurveIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj


