-- Prove2me | Definitions.hex_71.hex_94.Def_Development_WeilBound_CoreStatements_FlagImmersions_GeoNumOneLinear
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_GeoNumOneLinear
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:39:02.116509+00:00
-- url     : https://prove2.me/theorems/71948823-32c0-5a5e-bbe8-52338d4a5fd8
-- title:
--   Geo Num One Linear
-- statement:
--   Definitions and structural lemmas for Geo Num One Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/GeoNumOneLinear.lean

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_b3.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjDeg
import Definitions.hex_e1.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjContract
import Definitions.hex_65.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFnDegRelDeg
import Definitions.hex_01.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_GeoNum
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_67.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_FieldNumbersProjectionFormulaDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
section SlopeTestRemainingChoices
open ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter.PointVertical
end SlopeTestRemainingChoices
end RootFieldNumerics.Ref


