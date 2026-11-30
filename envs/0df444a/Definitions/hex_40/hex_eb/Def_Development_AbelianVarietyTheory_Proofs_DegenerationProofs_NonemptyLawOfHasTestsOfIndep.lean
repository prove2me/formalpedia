-- Prove2me | Definitions.hex_40.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLawOfHasTestsOfIndep
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLawOfHasTestsOfIndep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:49:59.24407+00:00
-- url     : https://prove2.me/theorems/40ebfcef-c3c8-4be2-be55-5ad02c41617c
-- title:
--   Nonempty Law Of Has Tests Of Indep
-- statement:
--   Definitions and structural lemmas for Nonempty Law Of Has Tests Of Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyLawOfHasTestsOfIndep.lean

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreEqSpecialFibreOfReductionIndepStatement
import Definitions.hex_76.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfRelativeDimensionGroupSchemeOfTestsStatement
import Definitions.hex_78.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestCartOfSpecialFibreSurjectiveStatement
import Definitions.hex_bd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreLawOfTestCartesianStatement
import Definitions.hex_0e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtensionStatement
import Definitions.hex_82.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosureStatement
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLawAbelianSchemeProperClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
namespace GlobalTheory.ZJ
end GlobalTheory.ZJ


