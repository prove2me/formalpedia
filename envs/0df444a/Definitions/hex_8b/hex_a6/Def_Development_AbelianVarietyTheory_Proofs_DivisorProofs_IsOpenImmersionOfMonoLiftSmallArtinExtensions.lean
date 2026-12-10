-- Prove2me | Definitions.hex_8b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionOfMonoLiftSmallArtinExtensions
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionOfMonoLiftSmallArtinExtensions
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T01:05:53.07103+00:00
-- url     : https://prove2.me/theorems/8ba610c4-6493-51b6-919f-358e0634c0eb
-- title:
--   Is Open Immersion Of Mono Lift Small Artin Extensions
-- statement:
--   Definitions and structural lemmas for Is Open Immersion Of Mono Lift Small Artin Extensions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionOfMonoLiftSmallArtinExtensions.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueFieldMapSurjectiveOfMonoStatement
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkRetractionOfSmallLiftingStatement
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfLocalRetractionsModMaximalIdealPowStatement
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
open IsLocalRing
namespace GlobalTheory.ArtinOpen
end GlobalTheory.ArtinOpen


