-- Prove2me | Definitions.hex_e2.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddMultiplicationPullbackThetaFamilyDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddMultiplicationPullbackThetaFamilyDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:01:39.370996+00:00
-- url     : https://prove2.me/theorems/e2cbb125-15f5-5994-bb14-81965b60797e
-- title:
--   Exists Odd Multiplication Pullback Theta Family Degree
-- statement:
--   Definitions and structural lemmas for Exists Odd Multiplication Pullback Theta Family Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOddMultiplicationPullbackThetaFamilyDegree.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulSecK
import Definitions.hex_e7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultiplicationPullbackIntegralFamilyOddStatement
import Definitions.hex_8d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicationPullbackFamilyNeZeroOddStatement
import Definitions.hex_24.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultiplicationPullbackGenericSectionCoverStatement
import Definitions.hex_cb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOddMultiplicationPullbackAtTraitStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


