-- Prove2me | Definitions.hex_42.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionCharacterValueConstantTermOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionCharacterValueConstantTermOneStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T19:08:27.556296+00:00
-- url     : https://prove2.me/theorems/42808f68-7fea-570e-99ed-20105343a754
-- title:
--   Torus Extension Character Value Constant Term One Statement
-- statement:
--   Definitions and structural lemmas for Torus Extension Character Value Constant Term One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionCharacterValueConstantTermOneStatement.lean

import Mathlib
import Definitions.hex_47.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionCharacterValueConstantTermOne
import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix


