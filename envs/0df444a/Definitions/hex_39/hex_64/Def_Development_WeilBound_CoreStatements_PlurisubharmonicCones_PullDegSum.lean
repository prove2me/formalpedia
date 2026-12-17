-- Prove2me | Definitions.hex_39.hex_64.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_PullDegSum
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_PullDegSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:57:43.578413+00:00
-- url     : https://prove2.me/theorems/39642c0d-4e08-59a8-b44a-09882080e965
-- title:
--   Pull Deg Sum
-- statement:
--   Definitions and structural lemmas for Pull Deg Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/PullDegSum.lean

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_84.hex_75.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RootIdxLast
import Definitions.hex_64.hex_b6.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HtLabelCongr
import Definitions.hex_f2.hex_83.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_JoinNormal
import Definitions.hex_b9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactDatumIntersectionStatement
import Definitions.hex_09.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionDatumDegreeSumStatement
import Definitions.hex_ca.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptMultihomogFormStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_18.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
namespace LevelTowerAlt.Comparison₂
section Last
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) [Fintype (CMType H)]
end Last
end LevelTowerAlt.Comparison₂


