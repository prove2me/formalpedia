-- Prove2me | Definitions.hex_df.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyUniformBound
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyUniformBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:48:17.653758+00:00
-- url     : https://prove2.me/theorems/df32c038-99e3-5cfa-bdb7-15188ad096f4
-- title:
--   Mixed Energy Uniform Bound
-- statement:
--   Definitions and structural lemmas for Mixed Energy Uniform Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedEnergyUniformBound.lean

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_25.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_TailBound
import Definitions.hex_d7.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Assembly
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
import Definitions.hex_02.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LemmaETailMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit
end GlobalTheory.CompanionTheory.Ar.Giv


