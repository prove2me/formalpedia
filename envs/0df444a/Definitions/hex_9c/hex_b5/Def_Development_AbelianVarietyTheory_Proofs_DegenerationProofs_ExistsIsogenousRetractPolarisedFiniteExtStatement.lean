-- Prove2me | Definitions.hex_9c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsogenousRetractPolarisedFiniteExtStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsogenousRetractPolarisedFiniteExtStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:40:44.22758+00:00
-- url     : https://prove2.me/theorems/9cb55326-350f-5c41-8e9f-dff138cc7926
-- title:
--   Exists Isogenous Retract Polarised Finite Ext Statement
-- statement:
--   Definitions and structural lemmas for Exists Isogenous Retract Polarised Finite Ext Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsogenousRetractPolarisedFiniteExtStatement.lean

import Mathlib
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsogenousRetractPolarisedFiniteExt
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


