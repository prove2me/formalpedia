-- Prove2me | Definitions.hex_c7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPicPatch
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPicPatch
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T16:55:14.82741+00:00
-- url     : https://prove2.me/theorems/c755bbd9-d216-56a5-90e9-2af1abe4c334
-- title:
--   Exists Pic Patch
-- statement:
--   Definitions and structural lemmas for Exists Pic Patch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPicPatch.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Glues
import Definitions.hex_04.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Matched
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleGeneratorOffClosedSubschemeStatement
import Definitions.hex_a0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatchingLineBundleGeneratorsNearPinchingPoStatement
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PinchingSquareGlueLineBundleOfLocalGeneratorsStatement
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
set_option autoImplicit false
namespace GlobalTheory.PinchLift
end GlobalTheory.PinchLift


