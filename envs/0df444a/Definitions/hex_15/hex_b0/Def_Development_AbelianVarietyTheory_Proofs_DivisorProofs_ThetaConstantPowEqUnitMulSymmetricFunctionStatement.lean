-- Prove2me | Definitions.hex_15.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantPowEqUnitMulSymmetricFunctionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantPowEqUnitMulSymmetricFunctionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:50:52.677435+00:00
-- url     : https://prove2.me/theorems/15b08610-67c9-5c64-af97-a6522bd3ee04
-- title:
--   Theta Constant Pow Eq Unit Mul Symmetric Function Statement
-- statement:
--   Definitions and structural lemmas for Theta Constant Pow Eq Unit Mul Symmetric Function Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantPowEqUnitMulSymmetricFunctionStatement.lean

import Mathlib
import Definitions.hex_95.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantPowEqUnitMulSymmetricFunction
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


