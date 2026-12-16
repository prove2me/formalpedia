-- Prove2me | Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddMultiplicationPullbackThetaFamilyDegreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddMultiplicationPullbackThetaFamilyDegreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:20:00.262478+00:00
-- url     : https://prove2.me/theorems/e066628d-9d6d-557f-85f0-d22736984a7a
-- title:
--   Exists Odd Multiplication Pullback Theta Family Degree Statement
-- statement:
--   Definitions and structural lemmas for Exists Odd Multiplication Pullback Theta Family Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOddMultiplicationPullbackThetaFamilyDegreeStatement.lean

import Mathlib
import Definitions.hex_e2.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddMultiplicationPullbackThetaFamilyDegree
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


