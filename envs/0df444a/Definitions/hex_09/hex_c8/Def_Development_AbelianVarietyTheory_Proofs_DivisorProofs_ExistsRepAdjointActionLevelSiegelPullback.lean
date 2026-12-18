-- Prove2me | Definitions.hex_09.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepAdjointActionLevelSiegelPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepAdjointActionLevelSiegelPullback
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T06:40:19.208975+00:00
-- url     : https://prove2.me/theorems/09c8a26e-07d3-598f-b165-3998454ccb40
-- title:
--   Exists Rep Adjoint Action Level Siegel Pullback
-- statement:
--   Definitions and structural lemmas for Exists Rep Adjoint Action Level Siegel Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepAdjointActionLevelSiegelPullback.lean

import Mathlib
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiFor
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRepRosatiOrderActionsSiegelStatement
import Definitions.hex_73.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRepresentingLinearLevelsAbelianSchemStatement
import Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiConditionOfGrpPullbackSquareStatement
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


