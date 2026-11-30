-- Prove2me | Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinityStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T07:21:01.551716+00:00
-- url     : https://prove2.me/theorems/108b6d08-e87e-4591-b818-bd1c1b7d9632
-- title:
--   Infinite Torsion Or Cocharacter Of Arc At Infinity Statement
-- statement:
--   Definitions and structural lemmas for Infinite Torsion Or Cocharacter Of Arc At Infinity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/InfiniteTorsionOrCocharacterOfArcAtInfinityStatement.lean

import Mathlib
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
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


