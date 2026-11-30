-- Prove2me | Definitions.hex_1e.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicPointsOfComponentStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicPointsOfComponentStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:35.114808+00:00
-- url     : https://prove2.me/theorems/1e5d68c3-a5d1-540e-8661-58e987a99019
-- title:
--   Holomorphic Points Of Component Statement
-- statement:
--   Definitions and structural lemmas for Holomorphic Points Of Component Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicPointsOfComponentStatement.lean

import Mathlib
import Definitions.hex_55.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicPointsOfComponent
import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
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
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp


