-- Prove2me | Definitions.hex_42.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIsLevelLiftOfPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIsLevelLiftOfPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T23:03:04.772645+00:00
-- url     : https://prove2.me/theorems/42c26a4b-0221-5526-a9ca-b9782c3153f7
-- title:
--   Harris Taylor Is Level Lift Of Point
-- statement:
--   Definitions and structural lemmas for Harris Taylor Is Level Lift Of Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorIsLevelLiftOfPoint.lean

import Mathlib
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_85.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateSimilitudePrimeToPPullbackSquareStatement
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
end GlobalTheory.UPel.HT


