-- Prove2me | Definitions.hex_18.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapSameBaseOrbit
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapSameBaseOrbit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:11:17.875433+00:00
-- url     : https://prove2.me/theorems/18524534-5542-524f-a9f1-017fc187dc17
-- title:
--   Flag Gap Same Base Orbit
-- statement:
--   Definitions and structural lemmas for Flag Gap Same Base Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapSameBaseOrbit.lean

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_43.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMetricExplicitMatrixFormStatement
import Definitions.hex_ad.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBlockMetricOffBoundaryStatement
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
import Definitions.hex_03.hex_31.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMetricRowEchelonLocalStatement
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
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW
end GlobalTheory.CompanionTheory.Ar.PB.StepW


