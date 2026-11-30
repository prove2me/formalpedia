-- Prove2me | Definitions.hex_a2.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricPullbackFamily
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricPullbackFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:36:46.095842+00:00
-- url     : https://prove2.me/theorems/a272d076-179b-5469-9ea0-dc466b97c7f9
-- title:
--   Base Metric Pullback Family
-- statement:
--   Definitions and structural lemmas for Base Metric Pullback Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BaseMetricPullbackFamily.lean

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_af.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsNullOfLocallyInZeros
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_ef.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariant
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_6e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedAtlasProjection
import Definitions.hex_f4.hex_a4.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HomogeneousLiftHolomorphicOnSnd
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


