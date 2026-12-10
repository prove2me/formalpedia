-- Prove2me | Definitions.hex_64.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGeneratorFiniteCoverNearPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGeneratorFiniteCoverNearPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T08:25:50.383269+00:00
-- url     : https://prove2.me/theorems/64407a07-7478-5d99-9d2f-29fb40473c68
-- title:
--   Exists Local Generator Finite Cover Near Point
-- statement:
--   Definitions and structural lemmas for Exists Local Generator Finite Cover Near Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalGeneratorFiniteCoverNearPoint.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Pinch
end GlobalTheory.Pinch


