-- Prove2me | Definitions.hex_c3.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapSquareSystem
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapSquareSystem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:12:58.050664+00:00
-- url     : https://prove2.me/theorems/c3439807-8f53-54fe-806a-5e203a5817af
-- title:
--   Flag Adjacent Swap Square System
-- statement:
--   Definitions and structural lemmas for Flag Adjacent Swap Square System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentSwapSquareSystem.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_f1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedAtlasProjectionStatement
import Definitions.hex_95.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositiveStatement
import Definitions.hex_d9.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDimensionCountStatement
import Definitions.hex_67.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsResolutionStatement
import Definitions.hex_aa.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsAnalyticStatement
import Definitions.hex_c6.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoMapPullbackEnergyStatement
import Definitions.hex_15.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsBaseMetricStatement
import Definitions.hex_03.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsDimensionStatement
import Definitions.hex_0f.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsLogResolutionStatement
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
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
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq
end GlobalTheory.CompanionTheory.Ar.PB.WSq


