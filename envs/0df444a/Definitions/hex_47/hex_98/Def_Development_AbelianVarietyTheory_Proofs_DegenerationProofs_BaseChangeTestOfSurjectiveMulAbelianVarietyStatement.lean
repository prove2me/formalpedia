-- Prove2me | Definitions.hex_47.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVarietyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVarietyStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:44:46.700956+00:00
-- url     : https://prove2.me/theorems/4798675f-d19b-51f1-a682-9b1e7ca472e3
-- title:
--   Base Change Test Of Surjective Mul Abelian Variety Statement
-- statement:
--   Definitions and structural lemmas for Base Change Test Of Surjective Mul Abelian Variety Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVarietyStatement.lean

import Mathlib
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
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


