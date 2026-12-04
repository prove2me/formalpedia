-- Prove2me | Definitions.hex_14.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataFubiniStudyStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataFubiniStudyStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:46:56.498884+00:00
-- url     : https://prove2.me/theorems/146a1e8f-1dfe-5db4-a990-4a83c4a1acfe
-- title:
--   Flag Analytic Data Fubini Study Statement
-- statement:
--   Definitions and structural lemmas for Flag Analytic Data Fubini Study Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAnalyticDataFubiniStudyStatement.lean

import Mathlib
import Definitions.hex_37.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDataFubiniStudy
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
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


