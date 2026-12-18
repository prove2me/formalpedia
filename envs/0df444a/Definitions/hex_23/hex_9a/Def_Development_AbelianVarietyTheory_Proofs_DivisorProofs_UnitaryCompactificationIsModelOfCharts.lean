-- Prove2me | Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactificationIsModelOfCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactificationIsModelOfCharts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T02:51:44.538069+00:00
-- url     : https://prove2.me/theorems/239a8475-1acf-5fa1-ac30-05f80113a0a8
-- title:
--   Unitary Compactification Is Model Of Charts
-- statement:
--   Definitions and structural lemmas for Unitary Compactification Is Model Of Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCompactificationIsModelOfCharts.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_77.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelQuotientRepresentsReduced
import Definitions.hex_50.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianDescentOfToricChartsCorrectedSeStatement
import Definitions.hex_4f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleOnDescendedGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UChart
end GlobalTheory.UChart


