-- Prove2me | Definitions.hex_1b.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsActionComplexPointStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsActionComplexPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:51:51.363782+00:00
-- url     : https://prove2.me/theorems/1bb5497d-b922-54f1-8ec3-688b5727f684
-- title:
--   Exists Action Complex Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Action Complex Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsActionComplexPointStatement.lean

import Mathlib
import Definitions.hex_a8.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsActionComplexPoint
import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric


