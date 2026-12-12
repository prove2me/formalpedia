-- Prove2me | Definitions.hex_5f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralThetaFamilyPrescribedLeadingTerm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralThetaFamilyPrescribedLeadingTerm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:36:12.894984+00:00
-- url     : https://prove2.me/theorems/5f55147a-4c4d-592f-a7c8-80102a262760
-- title:
--   Exists Integral Theta Family Prescribed Leading Term
-- statement:
--   Definitions and structural lemmas for Exists Integral Theta Family Prescribed Leading Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralThetaFamilyPrescribedLeadingTerm.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_32.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtR
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalEvenCharacterLeadingTermsMemMaximalIdealStatement
import Definitions.hex_be.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicIntegralReadingOfTrivialisationsStatement
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFamilyTranslatedMembersLeadingTimesIntegralStatement
import Definitions.hex_3d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicUnitMultipleFractionRingStatement
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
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
namespace GlobalTheory.ThFam
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
end GlobalTheory.ThFam


