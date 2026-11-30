-- Prove2me | Definitions.hex_ca.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicLiftRealisation
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicLiftRealisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:11:20.473338+00:00
-- url     : https://prove2.me/theorems/ca6718ef-fad2-5f3c-af64-b851b4d6c18e
-- title:
--   Local Holomorphic Lift Realisation
-- statement:
--   Definitions and structural lemmas for Local Holomorphic Lift Realisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalHolomorphicLiftRealisation.lean

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_16.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticLiftToLogResolution
import Definitions.hex_73.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationBijectiveDegreeOne
import Definitions.hex_80.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormNonvanishingAnalyticHarmonic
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


