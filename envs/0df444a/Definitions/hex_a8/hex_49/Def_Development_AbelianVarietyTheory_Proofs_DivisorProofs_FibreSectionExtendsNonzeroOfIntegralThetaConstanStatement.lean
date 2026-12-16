-- Prove2me | Definitions.hex_a8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSectionExtendsNonzeroOfIntegralThetaConstanStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSectionExtendsNonzeroOfIntegralThetaConstanStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:28:47.148735+00:00
-- url     : https://prove2.me/theorems/a849172f-2403-5a9e-a16a-4da1ecee91dd
-- title:
--   Fibre Section Extends Nonzero Of Integral Theta Constan Statement
-- statement:
--   Definitions and structural lemmas for Fibre Section Extends Nonzero Of Integral Theta Constan Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreSectionExtendsNonzeroOfIntegralThetaConstanStatement.lean

import Mathlib
import Definitions.hex_9e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSectionExtendsNonzeroOfIntegralThetaConstan
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


