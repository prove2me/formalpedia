-- Prove2me | Definitions.hex_d2.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBundleMetricLine
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_PartialFlagBundleMetricLine
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:14:27.179264+00:00
-- url     : https://prove2.me/theorems/d2347c93-776a-5d19-8e7b-c8a3436ebc63
-- title:
--   Partial Flag Bundle Metric Line
-- statement:
--   Definitions and structural lemmas for Partial Flag Bundle Metric Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PartialFlagBundleMetricLine.lean

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_b3.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularPotentialLogGrowthPshStatement
import Definitions.hex_0e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedAtlasSmoothPotentialLocalStatement
import Definitions.hex_95.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositiveStatement
import Definitions.hex_e1.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackThirdStatement
import Definitions.hex_6f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmoothStatement
import Definitions.hex_d4.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFirstStatement
import Definitions.hex_bd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackSecondStatement
import Definitions.hex_f0.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackThirdStatement
import Definitions.hex_00.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourthStatement
import Definitions.hex_97.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackFirstStatement
import Definitions.hex_5a.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapPullbackSecondStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
namespace GlobalTheory.CompanionTheory.Ar.PB
end GlobalTheory.CompanionTheory.Ar.PB


