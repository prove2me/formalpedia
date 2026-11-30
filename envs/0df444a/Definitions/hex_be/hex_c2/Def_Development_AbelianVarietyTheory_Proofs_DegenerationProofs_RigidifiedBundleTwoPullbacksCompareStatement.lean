-- Prove2me | Definitions.hex_be.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RigidifiedBundleTwoPullbacksCompareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RigidifiedBundleTwoPullbacksCompareStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:30:04.619925+00:00
-- url     : https://prove2.me/theorems/bec2ba8a-1e41-5310-a4bf-b1c10a20d0b3
-- title:
--   Rigidified Bundle Two Pullbacks Compare Statement
-- statement:
--   Definitions and structural lemmas for Rigidified Bundle Two Pullbacks Compare Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/RigidifiedBundleTwoPullbacksCompareStatement.lean

import Mathlib
import Definitions.hex_78.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RigidifiedBundleTwoPullbacksCompare
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis


