-- Prove2me | Definitions.hex_e4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionPairPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionPairPullback
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T08:52:55.646486+00:00
-- url     : https://prove2.me/theorems/e45cbf73-0f88-56a5-ab86-4880fee79acd
-- title:
--   Line Bundle Lift Obstruction Pair Pullback
-- statement:
--   Definitions and structural lemmas for Line Bundle Lift Obstruction Pair Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLiftObstructionPairPullback.lean

import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_7e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResPullURes
import Definitions.hex_fb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleLiftObstructionPullbackNaturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LBObs
end GlobalTheory.LBObs


