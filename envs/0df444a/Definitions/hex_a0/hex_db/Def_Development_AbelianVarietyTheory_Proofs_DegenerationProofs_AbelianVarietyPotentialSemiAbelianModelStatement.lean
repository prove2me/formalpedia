-- Prove2me | Definitions.hex_a0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianVarietyPotentialSemiAbelianModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianVarietyPotentialSemiAbelianModelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:07:52.338206+00:00
-- url     : https://prove2.me/theorems/a0dbae42-95b1-51bb-a36a-09ab4b2f5930
-- title:
--   Abelian Variety Potential Semi Abelian Model Statement
-- statement:
--   Definitions and structural lemmas for Abelian Variety Potential Semi Abelian Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/AbelianVarietyPotentialSemiAbelianModelStatement.lean

import Mathlib
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianVarietyPotentialSemiAbelianModel
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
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


