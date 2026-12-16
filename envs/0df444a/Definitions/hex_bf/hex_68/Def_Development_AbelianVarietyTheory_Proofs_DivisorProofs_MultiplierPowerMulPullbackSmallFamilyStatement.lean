-- Prove2me | Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierPowerMulPullbackSmallFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierPowerMulPullbackSmallFamilyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:24:33.639172+00:00
-- url     : https://prove2.me/theorems/bf68b741-93e0-5786-86bc-4358df9b3d0d
-- title:
--   Multiplier Power Mul Pullback Small Family Statement
-- statement:
--   Definitions and structural lemmas for Multiplier Power Mul Pullback Small Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplierPowerMulPullbackSmallFamilyStatement.lean

import Mathlib
import Definitions.hex_74.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplierPowerMulPullbackSmallFamily
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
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


