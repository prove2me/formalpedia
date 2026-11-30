-- Prove2me | Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTestPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTestPullbackStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:04:37.241524+00:00
-- url     : https://prove2.me/theorems/fc042619-6346-5223-a385-ae888fb6c1c5
-- title:
--   Is Test Pullback Statement
-- statement:
--   Definitions and structural lemmas for Is Test Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTestPullbackStatement.lean

import Mathlib
import Definitions.hex_1f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTestPullback
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat


