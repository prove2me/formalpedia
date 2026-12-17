-- Prove2me | Definitions.hex_76.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointRefinementsCompareUnif
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointRefinementsCompareUnif
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:56:41.364512+00:00
-- url     : https://prove2.me/theorems/768eb604-6713-543e-8063-e33a92ba94ae
-- title:
--   Exists Order Two Point Refinements Compare Unif
-- statement:
--   Definitions and structural lemmas for Exists Order Two Point Refinements Compare Unif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoPointRefinementsCompareUnif.lean

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_a7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionTwistOfSamePolarisedDataStatement
import Definitions.hex_d2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDataTranslateOrderTwoIsTwistStatement
import Definitions.hex_ec.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIsPullDegOfSameTorusTwistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.MumCmp
end GlobalTheory.MumCmp


