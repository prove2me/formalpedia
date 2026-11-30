-- Prove2me | Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsThetaKeyFamilyUniversalFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsThetaKeyFamilyUniversalFramesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:55:40.06283+00:00
-- url     : https://prove2.me/theorems/7bd6173f-ee6c-55ef-9ba4-7dad58be4b4e
-- title:
--   Exists Theta Key Family Universal Frames Statement
-- statement:
--   Definitions and structural lemmas for Exists Theta Key Family Universal Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsThetaKeyFamilyUniversalFramesStatement.lean

import Mathlib
import Definitions.hex_b7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsThetaKeyFamilyUniversalFrames
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw


