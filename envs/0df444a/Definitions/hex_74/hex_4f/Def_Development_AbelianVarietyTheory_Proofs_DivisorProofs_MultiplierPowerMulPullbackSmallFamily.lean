-- Prove2me | Definitions.hex_74.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierPowerMulPullbackSmallFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierPowerMulPullbackSmallFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:47:46.20067+00:00
-- url     : https://prove2.me/theorems/744fd6be-a0c8-59a3-9920-efe3d5c5ec0d
-- title:
--   Multiplier Power Mul Pullback Small Family
-- statement:
--   Definitions and structural lemmas for Multiplier Power Mul Pullback Small Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplierPowerMulPullbackSmallFamily.lean

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_f3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductSmallTwistedFunctionalEqnFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
namespace GlobalTheory.ZmPow
end GlobalTheory.ZmPow


