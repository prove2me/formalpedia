-- Prove2me | Definitions.hex_8d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFifth
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFifth
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T04:03:13.96501+00:00
-- url     : https://prove2.me/theorems/8d99880c-ba5f-5e76-bc7e-08c05f0561ca
-- title:
--   Flag Adjacent Chart Fifth
-- statement:
--   Definitions and structural lemmas for Flag Adjacent Chart Fifth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartFifth.lean

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_d3.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameMinorValueFormulaStatement
import Definitions.hex_e9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockLUFactorizationStatement
import Definitions.hex_97.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LUTwistRefactorizationStatement
import Definitions.hex_f5.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartTenthStatement
import Definitions.hex_ed.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameLUMinorValueStatement
import Definitions.hex_53.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedFrameValueFormulaStatement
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Onto
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Onto


