-- Prove2me | Definitions.hex_df.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFourth
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFourth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:19.120978+00:00
-- url     : https://prove2.me/theorems/df6c9baa-b76a-55c3-bdfa-ad6f23f0428b
-- title:
--   Two Point Fibre Chart Fourth
-- statement:
--   Definitions and structural lemmas for Two Point Fibre Chart Fourth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwoPointFibreChartFourth.lean

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_4c.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartFlagAnalyticMapStatement
import Definitions.hex_f2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothMinorOfSmoothMatrix
import Definitions.hex_0e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFunctionAnalyticOnChartStatement
import Definitions.hex_7a.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UnipotentValueNeZeroStatement
import Definitions.hex_5f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormNonvanishingAnalyticHarmonicStatement
import Definitions.hex_7f.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFirst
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
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib


