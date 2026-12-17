-- Prove2me | Definitions.hex_f4.hex_89.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AbelianPartIntegralPointBis
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_AbelianPartIntegralPointBis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:32:36.398625+00:00
-- url     : https://prove2.me/theorems/f4890b1b-ab0d-50b2-be52-462f9b4378a1
-- title:
--   Abelian Part Integral Point Bis
-- statement:
--   Definitions and structural lemmas for Abelian Part Integral Point Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AbelianPartIntegralPointBis.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_05.hex_b3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_InFibreLoc
import Definitions.hex_9f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSandwichOfHodgeTateFreeStatement
import Definitions.hex_65.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorExtendsDvrStatement
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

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
noncomputable section
namespace LevelTowerAlt
open LevelTowerAlt.LocalPrimeBound
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
end LevelTowerAlt


