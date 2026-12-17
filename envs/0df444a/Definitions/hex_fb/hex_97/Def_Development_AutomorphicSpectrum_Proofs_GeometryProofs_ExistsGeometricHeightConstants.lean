-- Prove2me | Definitions.hex_fb.hex_97.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGeometricHeightConstants
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGeometricHeightConstants
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:22:54.844929+00:00
-- url     : https://prove2.me/theorems/fb9702da-d03f-5e82-8488-0824df5c5812
-- title:
--   Exists Geometric Height Constants
-- statement:
--   Definitions and structural lemmas for Exists Geometric Height Constants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGeometricHeightConstants.lean

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_af.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspHeightUpperStatement
import Definitions.hex_f8.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeSumStatement
import Definitions.hex_bb.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionDegreeLowerStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TopNine
end GlobalTheory.CompanionTheory.Ar.Cusp.TopNine


