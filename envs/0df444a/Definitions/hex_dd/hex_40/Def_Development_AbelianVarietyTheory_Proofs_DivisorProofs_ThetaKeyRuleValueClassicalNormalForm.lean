-- Prove2me | Definitions.hex_dd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleValueClassicalNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleValueClassicalNormalForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:45:55.793073+00:00
-- url     : https://prove2.me/theorems/dd4053d8-1f39-55a7-b18e-7d6f9e956139
-- title:
--   Theta Key Rule Value Classical Normal Form
-- statement:
--   Definitions and structural lemmas for Theta Key Rule Value Classical Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeyRuleValueClassicalNormalForm.lean

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KeyFormulaIffClauses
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
namespace GlobalTheory.MBLow.Cl
end GlobalTheory.MBLow.Cl


