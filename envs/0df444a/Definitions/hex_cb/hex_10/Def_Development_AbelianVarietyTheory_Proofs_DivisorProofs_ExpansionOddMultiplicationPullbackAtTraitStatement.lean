-- Prove2me | Definitions.hex_cb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOddMultiplicationPullbackAtTraitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOddMultiplicationPullbackAtTraitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:59:05.040633+00:00
-- url     : https://prove2.me/theorems/cb105a25-9f86-5c2f-a5ae-920b616e7598
-- title:
--   Expansion Odd Multiplication Pullback At Trait Statement
-- statement:
--   Definitions and structural lemmas for Expansion Odd Multiplication Pullback At Trait Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionOddMultiplicationPullbackAtTraitStatement.lean

import Mathlib
import Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOddMultiplicationPullbackAtTrait
import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulSecK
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


