-- Prove2me | Definitions.hex_c2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechCocycleOneOnThickening
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechCocycleOneOnThickening
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T05:02:27.980485+00:00
-- url     : https://prove2.me/theorems/c28dc7bc-11df-5dac-8b58-44d926bf5056
-- title:
--   Exists Cech Cocycle One On Thickening
-- statement:
--   Definitions and structural lemmas for Exists Cech Cocycle One On Thickening, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechCocycleOneOnThickening.lean

import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CechPic
open TopologicalSpace
end GlobalTheory.CechPic


