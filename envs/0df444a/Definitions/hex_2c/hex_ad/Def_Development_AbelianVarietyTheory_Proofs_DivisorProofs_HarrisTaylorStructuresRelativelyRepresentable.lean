-- Prove2me | Definitions.hex_2c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorStructuresRelativelyRepresentable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorStructuresRelativelyRepresentable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:44:07.22507+00:00
-- url     : https://prove2.me/theorems/2cadf494-8d82-53f2-8f9b-42952742e763
-- title:
--   Harris Taylor Structures Relatively Representable
-- statement:
--   Definitions and structural lemmas for Harris Taylor Structures Relatively Representable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorStructuresRelativelyRepresentable.lean

import Mathlib
import Definitions.hex_e2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToSiegAmple
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiFor
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepAdjointActionLevelSiegelPullbackStatement
import Definitions.hex_c1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieTateLociClosedSiegelPullbackStatement
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieTateConditionsIffPullbacksStatement
import Definitions.hex_42.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectOverLieTateLocusStatement
import Definitions.hex_ee.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectMapOfCommonPullbackStatement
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
end GlobalTheory.UPel.HT


