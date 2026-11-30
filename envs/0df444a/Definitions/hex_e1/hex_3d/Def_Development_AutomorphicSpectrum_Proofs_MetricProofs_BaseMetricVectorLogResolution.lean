-- Prove2me | Definitions.hex_e1.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricVectorLogResolution
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricVectorLogResolution
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:30:16.95571+00:00
-- url     : https://prove2.me/theorems/e13de41b-e759-52d9-b9c9-d52e6ed410b4
-- title:
--   Base Metric Vector Log Resolution
-- statement:
--   Definitions and structural lemmas for Base Metric Vector Log Resolution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BaseMetricVectorLogResolution.lean

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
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
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
def hline {Ψ : Type} {N : ℕ} (h₀ : Ψ → Matrix (Fin N) (Fin N) ℂ) (s : ℂ) (τ' : Ψ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 - s) • h₀ τ' + s • (1 : Matrix (Fin N) (Fin N) ℂ)
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens


