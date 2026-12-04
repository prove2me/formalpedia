-- Prove2me | Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionOfSurjectiveOfDimEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionOfSurjectiveOfDimEqStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:21:34.48332+00:00
-- url     : https://prove2.me/theorems/c7c3564d-2099-5031-b3b8-cf23e807bdff
-- title:
--   Torus Extension Of Surjective Of Dim Eq Statement
-- statement:
--   Definitions and structural lemmas for Torus Extension Of Surjective Of Dim Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusExtensionOfSurjectiveOfDimEqStatement.lean

import Mathlib
import Definitions.hex_d9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionOfSurjectiveOfDimEq
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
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
open GlobalTheory.SS


