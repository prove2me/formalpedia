-- Prove2me | Definitions.hex_fa.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshLogGrowthBoundedNearPunctureStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_PshLogGrowthBoundedNearPunctureStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:01:51.636565+00:00
-- url     : https://prove2.me/theorems/fa95c04d-a4a4-5390-a497-2296be38db09
-- title:
--   Psh Log Growth Bounded Near Puncture Statement
-- statement:
--   Definitions and structural lemmas for Psh Log Growth Bounded Near Puncture Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PshLogGrowthBoundedNearPunctureStatement.lean

import Mathlib
import Definitions.hex_6a.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshLogGrowthBoundedNearPuncture
import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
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


