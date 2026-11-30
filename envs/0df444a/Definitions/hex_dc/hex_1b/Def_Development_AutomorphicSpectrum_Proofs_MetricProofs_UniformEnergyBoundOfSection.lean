-- Prove2me | Definitions.hex_dc.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSection
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformEnergyBoundOfSection
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:04:21.802456+00:00
-- url     : https://prove2.me/theorems/dc1b64af-b23c-5334-b1bc-d5dad331d25b
-- title:
--   Uniform Energy Bound Of Section
-- statement:
--   Definitions and structural lemmas for Uniform Energy Bound Of Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformEnergyBoundOfSection.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_d4.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TailDimZero
import Theorems.hex_22.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_dim_zero_7af5e4d95d0d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit (TailLogBound tail tailLogBound_dim_zero)
end GlobalTheory.CompanionTheory.Ar.Giv


