-- Prove2me | Definitions.hex_7c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsEquivYEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsEquivYEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:18:43.793235+00:00
-- url     : https://prove2.me/theorems/7cfe2175-d7c4-4c3b-a5f3-708011f75bb1
-- title:
--   Exists Equiv YEq Zero
-- statement:
--   Definitions and structural lemmas for Exists Equiv YEq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsEquivYEqZero.lean

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
namespace GlobalTheory.ZH
end GlobalTheory.ZH


