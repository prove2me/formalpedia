-- Prove2me | Definitions.hex_70.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPullbackAbelianMapUniqueOfBaseEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPullbackAbelianMapUniqueOfBaseEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:44:22.635167+00:00
-- url     : https://prove2.me/theorems/705ccb01-a9ff-5875-96b6-5318d10bde7b
-- title:
--   Harris Taylor Pullback Abelian Map Unique Of Base Eq
-- statement:
--   Definitions and structural lemmas for Harris Taylor Pullback Abelian Map Unique Of Base Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorPullbackAbelianMapUniqueOfBaseEq.lean

import Mathlib
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_53.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullClsDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped CategoryTheory.Obj
namespace GlobalTheory.UPel.HT.Rigid
open GlobalTheory.CechPic
end GlobalTheory.UPel.HT.Rigid


