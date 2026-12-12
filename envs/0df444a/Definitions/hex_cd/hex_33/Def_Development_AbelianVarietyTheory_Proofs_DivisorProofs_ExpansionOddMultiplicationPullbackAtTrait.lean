-- Prove2me | Definitions.hex_cd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOddMultiplicationPullbackAtTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionOddMultiplicationPullbackAtTrait
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:34:49.677728+00:00
-- url     : https://prove2.me/theorems/cd335184-04ff-525c-a223-02ca3b047906
-- title:
--   Expansion Odd Multiplication Pullback At Trait
-- statement:
--   Definitions and structural lemmas for Expansion Odd Multiplication Pullback At Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionOddMultiplicationPullbackAtTrait.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulSecK
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFamPull
import Definitions.hex_02.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFrameIsUnitAlongSection
import Definitions.hex_b8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackCommutingEndomorphismGeneraStatement
import Definitions.hex_ad.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicationPullbackTraitGenericConditionStatement
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicationPullbacksDifferByUnitStatement
import Definitions.hex_bc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionMultiplicationPullbackTraitDegreeOneStatement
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


