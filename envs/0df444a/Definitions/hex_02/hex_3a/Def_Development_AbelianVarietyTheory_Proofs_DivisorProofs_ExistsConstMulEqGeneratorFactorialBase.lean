-- Prove2me | Definitions.hex_02.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqGeneratorFactorialBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqGeneratorFactorialBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T16:01:58.26554+00:00
-- url     : https://prove2.me/theorems/023ad152-c547-5c18-b466-6176c65da7e8
-- title:
--   Exists Const Mul Eq Generator Factorial Base
-- statement:
--   Definitions and structural lemmas for Exists Const Mul Eq Generator Factorial Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstMulEqGeneratorFactorialBase.lean

import Mathlib
import Definitions.hex_2f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnit
import Definitions.hex_21.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqUnitOnOpen
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_11.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulUnitAtCodimOneOfFactorialBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.MBX
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.GlobalVerticalUnit
open GlobalTheory.VerticalUnit
end GlobalTheory.GlobalVerticalUnit


