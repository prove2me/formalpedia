-- Prove2me | Definitions.hex_ef.hex_8f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCWLine
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XCWLine
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T23:02:00.644966+00:00
-- url     : https://prove2.me/theorems/ef8f6f28-427b-5644-91cf-7947994129b0
-- title:
--   XCWLine
-- statement:
--   Definitions and structural lemmas for XCWLine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCWLine.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_d4.hex_42.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPenFrame
import Definitions.hex_d5.hex_72.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorElementaryColumnOp
import Definitions.hex_d7.hex_67.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPositivePeriodLine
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


