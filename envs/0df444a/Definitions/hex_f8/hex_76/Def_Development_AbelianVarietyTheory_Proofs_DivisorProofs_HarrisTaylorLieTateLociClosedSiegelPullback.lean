-- Prove2me | Definitions.hex_f8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieTateLociClosedSiegelPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieTateLociClosedSiegelPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:58:49.319349+00:00
-- url     : https://prove2.me/theorems/f87696c3-13bf-5461-9edd-3e45d42955ba
-- title:
--   Harris Taylor Lie Tate Loci Closed Siegel Pullback
-- statement:
--   Definitions and structural lemmas for Harris Taylor Lie Tate Loci Closed Siegel Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieTateLociClosedSiegelPullback.lean

import Mathlib
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiFor
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_61.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieOcExistsSpMap
import Definitions.hex_f2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeomAtIffOfSpecializes
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersionOfAffinePointsStatement
import Definitions.hex_b2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionRestrictClopenFactorizationStatement
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorPreObjectOfSiegelPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.SiegelTor
end GlobalTheory.UPel.HT


