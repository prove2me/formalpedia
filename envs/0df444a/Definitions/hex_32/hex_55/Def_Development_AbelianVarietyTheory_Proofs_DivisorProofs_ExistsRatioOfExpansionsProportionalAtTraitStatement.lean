-- Prove2me | Definitions.hex_32.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatioOfExpansionsProportionalAtTraitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatioOfExpansionsProportionalAtTraitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:00:58.578657+00:00
-- url     : https://prove2.me/theorems/3255f714-b9a3-5b67-b0cf-f01f69aa55bd
-- title:
--   Exists Ratio Of Expansions Proportional At Trait Statement
-- statement:
--   Definitions and structural lemmas for Exists Ratio Of Expansions Proportional At Trait Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRatioOfExpansionsProportionalAtTraitStatement.lean

import Mathlib
import Definitions.hex_a6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatioOfExpansionsProportionalAtTrait
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


