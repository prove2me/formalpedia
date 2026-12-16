-- Prove2me | Definitions.hex_52.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibreIsoTorusExtensionBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedFibreIsoTorusExtensionBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:43:59.309055+00:00
-- url     : https://prove2.me/theorems/5269c4c8-69ae-5591-b0fd-17e00a17d01d
-- title:
--   Exists Closed Fibre Iso Torus Extension Base Change
-- statement:
--   Definitions and structural lemmas for Exists Closed Fibre Iso Torus Extension Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedFibreIsoTorusExtensionBaseChange.lean

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullPt
import Definitions.hex_1f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCocycleUnit
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_52.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackThickeningOfCarriesTorusCoordinatesStatement
import Definitions.hex_40.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointOfThickeningEqTransportStatement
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


