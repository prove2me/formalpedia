-- Prove2me | Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIsUnitDividingThetaConstantNeZeroDvdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIsUnitDividingThetaConstantNeZeroDvdStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:05:58.221881+00:00
-- url     : https://prove2.me/theorems/764a3936-e0b1-5014-b4cd-75e13ea92a84
-- title:
--   Level Is Unit Dividing Theta Constant Ne Zero Dvd Statement
-- statement:
--   Definitions and structural lemmas for Level Is Unit Dividing Theta Constant Ne Zero Dvd Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelIsUnitDividingThetaConstantNeZeroDvdStatement.lean

import Mathlib
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIsUnitDividingThetaConstantNeZeroDvd
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


