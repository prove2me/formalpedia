-- Prove2me | Definitions.hex_b2.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChart
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChart
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:35:57.281042+00:00
-- url     : https://prove2.me/theorems/b2016ded-9918-4d3f-879e-d80a6a5e2f07
-- title:
--   Local Holomorphic Exponential Chart
-- statement:
--   Definitions and structural lemmas for Local Holomorphic Exponential Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalHolomorphicExponentialChart.lean

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_a4.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChartStatement
import Definitions.hex_5b.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstantsStatement
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExpChartStandardSmoothStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Flat
end GlobalTheory.CompanionTheory.Ar.Flat


