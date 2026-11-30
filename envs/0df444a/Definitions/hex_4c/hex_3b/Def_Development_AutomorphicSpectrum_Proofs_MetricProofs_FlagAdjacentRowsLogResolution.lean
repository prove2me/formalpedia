-- Prove2me | Definitions.hex_4c.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsLogResolution
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsLogResolution
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:15:15.683208+00:00
-- url     : https://prove2.me/theorems/4c3bf843-08b1-51e5-9067-e340f50c41fc
-- title:
--   Flag Adjacent Rows Log Resolution
-- statement:
--   Definitions and structural lemmas for Flag Adjacent Rows Log Resolution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentRowsLogResolution.lean

import Mathlib
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_ba.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartSecondStatement
import Definitions.hex_cd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartThirdStatement
import Definitions.hex_4e.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFourthStatement
import Definitions.hex_38.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartSixthStatement
import Definitions.hex_e5.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartSeventhStatement
import Definitions.hex_16.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreTwistedResolutionStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
noncomputable section


