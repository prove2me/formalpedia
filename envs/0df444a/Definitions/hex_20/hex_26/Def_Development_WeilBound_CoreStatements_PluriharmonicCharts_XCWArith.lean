-- Prove2me | Definitions.hex_20.hex_26.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCWArith
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XCWArith
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T23:01:32.622056+00:00
-- url     : https://prove2.me/theorems/2026a224-1c5f-5686-9dc9-1bf93dbeca54
-- title:
--   XCWArith
-- statement:
--   Definitions and structural lemmas for XCWArith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCWArith.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_d4.hex_42.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPenFrame
import Definitions.hex_d5.hex_72.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorElementaryColumnOp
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


