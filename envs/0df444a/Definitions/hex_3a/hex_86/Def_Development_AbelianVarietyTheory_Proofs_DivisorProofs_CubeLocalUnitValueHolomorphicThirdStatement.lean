-- Prove2me | Definitions.hex_3a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeLocalUnitValueHolomorphicThirdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeLocalUnitValueHolomorphicThirdStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T20:46:18.79992+00:00
-- url     : https://prove2.me/theorems/3a866643-04cb-5fb6-be10-9d34c851fdd4
-- title:
--   Cube Local Unit Value Holomorphic Third Statement
-- statement:
--   Definitions and structural lemmas for Cube Local Unit Value Holomorphic Third Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeLocalUnitValueHolomorphicThirdStatement.lean

import Mathlib
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeLocalUnitValueHolomorphicThird
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubF
import Definitions.hex_e1.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexCubeAbelianPointThetaFaceEqPartialSum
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
open GlobalTheory GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.CubHol
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


