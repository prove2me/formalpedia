-- Prove2me | Definitions.hex_6b.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFirst
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_TwoPointFibreChartFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:21:08.005722+00:00
-- url     : https://prove2.me/theorems/6b9747bc-508d-5c8d-9a13-2c56c90bb11d
-- title:
--   Two Point Fibre Chart First
-- statement:
--   Definitions and structural lemmas for Two Point Fibre Chart First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwoPointFibreChartFirst.lean

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_73.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationBijectiveDegreeOne
import Definitions.hex_c0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFunctionAnalyticOnChart
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtHolomorphicComposition
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib


