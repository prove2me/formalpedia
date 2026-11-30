-- Prove2me | Definitions.hex_71.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjectionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjectionStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:51:09.473343+00:00
-- url     : https://prove2.me/theorems/71090559-91dc-54bb-af4d-ff81aac669be
-- title:
--   Compatible Chart Product Projection Statement
-- statement:
--   Definitions and structural lemmas for Compatible Chart Product Projection Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompatibleChartProductProjectionStatement.lean

import Mathlib
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjection
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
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


