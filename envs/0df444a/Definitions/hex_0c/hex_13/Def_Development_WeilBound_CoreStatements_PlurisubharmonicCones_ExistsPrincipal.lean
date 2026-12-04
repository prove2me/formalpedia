-- Prove2me | Definitions.hex_0c.hex_13.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPrincipal
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPrincipal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:37:28.662923+00:00
-- url     : https://prove2.me/theorems/0c13980f-5946-5274-a087-28fdf16c00d5
-- title:
--   Exists Principal
-- statement:
--   Definitions and structural lemmas for Exists Principal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPrincipal.lean

import Mathlib
import Definitions.hex_48.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolUnifPeriodMatrixMiddle
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
import Definitions.hex_19.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace LevelTowerAlt.Val
open GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.UU GlobalTheory.CompanionTheory.Ar.QuotLoc.Pair
end LevelTowerAlt.Val


