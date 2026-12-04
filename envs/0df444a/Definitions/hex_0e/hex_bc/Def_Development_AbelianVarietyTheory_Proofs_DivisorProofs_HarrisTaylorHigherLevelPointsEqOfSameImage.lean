-- Prove2me | Definitions.hex_0e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHigherLevelPointsEqOfSameImage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHigherLevelPointsEqOfSameImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T22:31:05.543859+00:00
-- url     : https://prove2.me/theorems/0ebc97bd-268d-51d8-b6f7-37cac77f4bd0
-- title:
--   Harris Taylor Higher Level Points Eq Of Same Image
-- statement:
--   Definitions and structural lemmas for Harris Taylor Higher Level Points Eq Of Same Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorHigherLevelPointsEqOfSameImage.lean

import Mathlib
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_39.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackTer
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory.UPel.HT.MapComp
namespace GlobalTheory.UPel.HT.LiftUniq
end GlobalTheory.UPel.HT.LiftUniq


