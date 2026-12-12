-- Prove2me | Definitions.hex_9b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalThetaDescriptionAbelianPart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalThetaDescriptionAbelianPart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:40:24.318787+00:00
-- url     : https://prove2.me/theorems/9be12053-cd87-5385-9a83-4e61af17a2f0
-- title:
--   Exists Classical Theta Description Abelian Part
-- statement:
--   Definitions and structural lemmas for Exists Classical Theta Description Abelian Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassicalThetaDescriptionAbelianPart.lean

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_56.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalAbelianPartValuesOfNormalFormStatement
import Definitions.hex_d9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalThetaNormalFormKeyDatumStatement
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyRuleValueClassicalNormalFormStatement
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_3d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationThetaSectionNonvanishingFibresStatement
import Definitions.hex_e9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorOfDualPointAdditiveLieCombStatement
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeyDatumBaseChangeLieBasisChangeDetPowStatement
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
namespace GlobalTheory.MBLow.AbCl
end GlobalTheory.MBLow.AbCl


