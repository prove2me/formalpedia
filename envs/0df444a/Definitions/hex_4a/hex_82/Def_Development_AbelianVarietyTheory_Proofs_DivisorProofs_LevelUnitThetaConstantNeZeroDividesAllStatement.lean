-- Prove2me | Definitions.hex_4a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelUnitThetaConstantNeZeroDividesAllStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelUnitThetaConstantNeZeroDividesAllStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:06:22.685453+00:00
-- url     : https://prove2.me/theorems/4a827880-06ab-5982-b24d-ac1767e012ca
-- title:
--   Level Unit Theta Constant Ne Zero Divides All Statement
-- statement:
--   Definitions and structural lemmas for Level Unit Theta Constant Ne Zero Divides All Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelUnitThetaConstantNeZeroDividesAllStatement.lean

import Mathlib
import Definitions.hex_e3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelUnitThetaConstantNeZeroDividesAll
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


