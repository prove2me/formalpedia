-- Prove2me | Definitions.hex_55.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListFieldExtensionEqUpToPerm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListFieldExtensionEqUpToPerm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:30:00.021245+00:00
-- url     : https://prove2.me/theorems/55e59d2c-af1a-5c06-90d3-7c75a7ef00b2
-- title:
--   Theta Constant List Field Extension Eq Up To Perm
-- statement:
--   Definitions and structural lemmas for Theta Constant List Field Extension Eq Up To Perm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantListFieldExtensionEqUpToPerm.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_89.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaConstantListOfFibrePullbackFieldExtensionStatement
import Definitions.hex_95.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListsUniqueUpToPermScalarStatement
import Definitions.hex_a2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreIffOfGrpPullbackStatement
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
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
noncomputable section
namespace GlobalTheory.UMin.SymCmp
end GlobalTheory.UMin.SymCmp


