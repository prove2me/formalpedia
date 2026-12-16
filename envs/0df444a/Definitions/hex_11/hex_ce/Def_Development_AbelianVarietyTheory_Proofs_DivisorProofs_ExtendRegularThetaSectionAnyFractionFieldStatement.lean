-- Prove2me | Definitions.hex_11.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendRegularThetaSectionAnyFractionFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendRegularThetaSectionAnyFractionFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:14:34.563734+00:00
-- url     : https://prove2.me/theorems/11ce5bc0-8112-5077-90fa-b18d7a59c74a
-- title:
--   Extend Regular Theta Section Any Fraction Field Statement
-- statement:
--   Definitions and structural lemmas for Extend Regular Theta Section Any Fraction Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendRegularThetaSectionAnyFractionFieldStatement.lean

import Mathlib
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendRegularThetaSectionAnyFractionField
import Mathlib
import Definitions.hex_ad.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSecZero
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_a8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSectionExtendsNonzeroOfIntegralThetaConstanStatement
import Definitions.hex_f8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreIffOfGrpPullback
import Definitions.hex_1a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaConstantListOfFibrePullbackFieldExtension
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
open GlobalTheory.ProjSpace GlobalTheory.UMin.ThBdl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


