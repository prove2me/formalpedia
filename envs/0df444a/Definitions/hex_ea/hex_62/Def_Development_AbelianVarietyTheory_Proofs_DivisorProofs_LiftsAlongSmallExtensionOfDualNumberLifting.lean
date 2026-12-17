-- Prove2me | Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongSmallExtensionOfDualNumberLifting
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongSmallExtensionOfDualNumberLifting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:21:29.601091+00:00
-- url     : https://prove2.me/theorems/ea620960-a516-5b30-980e-b749408a69ee
-- title:
--   Lifts Along Small Extension Of Dual Number Lifting
-- statement:
--   Definitions and structural lemmas for Lifts Along Small Extension Of Dual Number Lifting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsAlongSmallExtensionOfDualNumberLifting.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_47.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFamilyAgreeingSmallExtensionTangStatement
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothExistsPointLiftSquareZeroLocalRingStatement
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleFamilyCalculusRulesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DualOpen
end GlobalTheory.DualOpen


