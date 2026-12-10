-- Prove2me | Definitions.hex_4c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongPrincipalSmallExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlongPrincipalSmallExtension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T04:59:16.526316+00:00
-- url     : https://prove2.me/theorems/4c541b74-cac4-5ece-bbca-ae4c0aea664f
-- title:
--   Lifts Along Principal Small Extension
-- statement:
--   Definitions and structural lemmas for Lifts Along Principal Small Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsAlongPrincipalSmallExtension.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_7f.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsAlong
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_37.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleFamilyCalculusRules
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DualOpen
end GlobalTheory.DualOpen


