-- Prove2me | Definitions.hex_2b.hex_63.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushCentre
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_DegPushCentre
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:08:52.305895+00:00
-- url     : https://prove2.me/theorems/2b632f58-c408-5336-b76d-5771a728d6b8
-- title:
--   Deg Push Centre
-- statement:
--   Definitions and structural lemmas for Deg Push Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushCentre.lean

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_42.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
end SheetDecomposition


