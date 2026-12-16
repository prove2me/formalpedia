-- Prove2me | Definitions.hex_51.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsRelParam
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsRelParam
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:40:03.027464+00:00
-- url     : https://prove2.me/theorems/5112ff11-1142-5521-acdf-d326e6af6c2e
-- title:
--   Is Regular Local Ring And Is Rel Param
-- statement:
--   Definitions and structural lemmas for Is Regular Local Ring And Is Rel Param, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularLocalRingAndIsRelParam.lean

import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsDomainOfIsComplAt
import Definitions.hex_58.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingOfFlatOfMapComapMaximalIdeal
import Definitions.hex_6c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentIndepOfIsComplAt
import Definitions.hex_d0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFibreRegularLocalRing
import Definitions.hex_50.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkNormalFlatOfSmoothOverRegularLocal
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_3a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSurjectiveOfIsCplAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TChart
end GlobalTheory.TChart


