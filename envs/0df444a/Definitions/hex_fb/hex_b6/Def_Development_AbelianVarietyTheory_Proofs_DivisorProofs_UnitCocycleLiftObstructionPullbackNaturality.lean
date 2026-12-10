-- Prove2me | Definitions.hex_fb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleLiftObstructionPullbackNaturality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleLiftObstructionPullbackNaturality
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:15:14.491313+00:00
-- url     : https://prove2.me/theorems/fbb61392-4fb3-5fec-b68f-41b4699ca459
-- title:
--   Unit Cocycle Lift Obstruction Pullback Naturality
-- statement:
--   Definitions and structural lemmas for Unit Cocycle Lift Obstruction Pullback Naturality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitCocycleLiftObstructionPullbackNaturality.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_bb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentationSigmaMapNatural
import Definitions.hex_42.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAugmentationTensorSigmaMap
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
namespace GlobalTheory.LBObs
end GlobalTheory.LBObs


