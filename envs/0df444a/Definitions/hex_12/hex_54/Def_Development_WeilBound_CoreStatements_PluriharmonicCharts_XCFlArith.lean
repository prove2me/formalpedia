-- Prove2me | Definitions.hex_12.hex_54.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFlArith
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFlArith
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T22:58:50.411151+00:00
-- url     : https://prove2.me/theorems/12540755-8ed4-57a1-8ac4-963a29d34600
-- title:
--   XCFl Arith
-- statement:
--   Definitions and structural lemmas for XCFl Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCFlArith.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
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


