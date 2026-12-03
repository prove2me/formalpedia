-- Prove2me | Definitions.hex_4d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticBadLocusNull
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticBadLocusNull
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T03:55:00.844835+00:00
-- url     : https://prove2.me/theorems/4d037b36-604a-51dc-a727-c01f12bd6698
-- title:
--   Flag Analytic Bad Locus Null
-- statement:
--   Definitions and structural lemmas for Flag Analytic Bad Locus Null, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAnalyticBadLocusNull.lean

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_1e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsAnalytic
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricPullbackFamilyStatement
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDenseGoodPointsStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC


