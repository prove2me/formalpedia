-- Prove2me | Definitions.hex_0a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLinCombIffPullbackMulGenerator
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLinCombIffPullbackMulGenerator
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:12:28.913817+00:00
-- url     : https://prove2.me/theorems/0aad7c21-6a8c-4c0b-ab51-a81fdb72fcce
-- title:
--   Is Lin Comb Iff Pullback Mul Generator
-- statement:
--   Definitions and structural lemmas for Is Lin Comb Iff Pullback Mul Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsLinCombIffPullbackMulGenerator.lean

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
namespace GlobalTheory.ZH.UFib
end GlobalTheory.ZH.UFib
end


