-- Prove2me | Definitions.hex_0b.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThJetOfNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThJetOfNormalForm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T08:26:31.293017+00:00
-- url     : https://prove2.me/theorems/0bb4d228-b99b-59e2-9c24-91996ebf9035
-- title:
--   Th Jet Of Normal Form
-- statement:
--   Definitions and structural lemmas for Th Jet Of Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThJetOfNormalForm.lean

import Mathlib
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCharEntireNeZeroAutomorphy
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionInverseImageBaseProductFunctionStatement
import Definitions.hex_a1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalisedMultiplicationPullbackFunctionStatement
import Definitions.hex_69.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymLiftTorsionPointClassicalActionStatement
import Definitions.hex_37.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueTangentLiftEqFirstJetStatement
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
namespace GlobalTheory.MBLow.Cl
end GlobalTheory.MBLow.Cl


