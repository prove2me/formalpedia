-- Prove2me | Definitions.hex_75.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpen
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpen
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:05:26.330247+00:00
-- url     : https://prove2.me/theorems/756e4819-1179-417f-ac68-9c29dc001040
-- title:
--   Frame Data Local Resolution Open
-- statement:
--   Definitions and structural lemmas for Frame Data Local Resolution Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FrameDataLocalResolutionOpen.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_93.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecond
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.PFl.Exact
end GlobalTheory.CompanionTheory.Ar.PB.PFl.Exact


