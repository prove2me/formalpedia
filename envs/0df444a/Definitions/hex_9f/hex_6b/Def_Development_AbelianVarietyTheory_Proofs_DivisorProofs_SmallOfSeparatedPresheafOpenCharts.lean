-- Prove2me | Definitions.hex_9f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOfSeparatedPresheafOpenCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallOfSeparatedPresheafOpenCharts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:44:15.81942+00:00
-- url     : https://prove2.me/theorems/9f6b41d3-3de9-5f54-8d15-2e7c0d92b3eb
-- title:
--   Small Of Separated Presheaf Open Charts
-- statement:
--   Definitions and structural lemmas for Small Of Separated Presheaf Open Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallOfSeparatedPresheafOpenCharts.lean

import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PicGlue
end GlobalTheory.PicGlue


