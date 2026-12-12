-- Prove2me | Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionExpandingThetaFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionExpandingThetaFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:52:51.683516+00:00
-- url     : https://prove2.me/theorems/a920587c-7807-56bd-952b-d129007c6b22
-- title:
--   Exists Integral Section Expanding Theta Family
-- statement:
--   Definitions and structural lemmas for Exists Integral Section Expanding Theta Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralSectionExpandingThetaFamily.lean

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntFamPull
import Definitions.hex_a4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpandsAtSectionUniformised
import Definitions.hex_3e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowSectionTransportPullbackIsoStatement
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
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


