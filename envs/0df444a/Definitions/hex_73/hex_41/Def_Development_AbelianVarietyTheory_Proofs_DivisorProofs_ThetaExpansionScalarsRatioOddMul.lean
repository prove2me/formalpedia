-- Prove2me | Definitions.hex_73.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExpansionScalarsRatioOddMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaExpansionScalarsRatioOddMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:27:59.469483+00:00
-- url     : https://prove2.me/theorems/73416b65-3405-527f-84ac-a9dc100b6ac6
-- title:
--   Theta Expansion Scalars Ratio Odd Mul
-- statement:
--   Definitions and structural lemmas for Theta Expansion Scalars Ratio Odd Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaExpansionScalarsRatioOddMul.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddMultiplicationPullbackThetaFamilyDegreeStatement
import Definitions.hex_16.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionScalarArbitraryOfMembersZeroStatement
import Definitions.hex_b0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionSecondScalarDeterminedOfNonzeroStatement
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverTraitExpansionScaleBothScalarsStatement
import Definitions.hex_32.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatioOfExpansionsProportionalAtTraitStatement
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


