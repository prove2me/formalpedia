-- Prove2me | Definitions.hex_31.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullbackStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullbackStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T09:30:17.436247+00:00
-- url     : https://prove2.me/theorems/31dd60d9-047d-5492-91c3-f401096daa99
-- title:
--   Log Resolution Compatible Pullback Statement
-- statement:
--   Definitions and structural lemmas for Log Resolution Compatible Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCompatiblePullbackStatement.lean

import Mathlib
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical


