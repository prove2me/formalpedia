-- Prove2me | Definitions.hex_18.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodRiemannLatticeFibreStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodRiemannLatticeFibreStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:55:44.50957+00:00
-- url     : https://prove2.me/theorems/18488b82-99fc-5668-99b1-f5a66036379e
-- title:
--   Period Riemann Lattice Fibre Statement
-- statement:
--   Definitions and structural lemmas for Period Riemann Lattice Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodRiemannLatticeFibreStatement.lean

import Mathlib
import Definitions.hex_fc.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodRiemannLatticeFibre
import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx


