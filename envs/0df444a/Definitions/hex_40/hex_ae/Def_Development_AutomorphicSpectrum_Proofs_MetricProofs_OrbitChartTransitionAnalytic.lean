-- Prove2me | Definitions.hex_40.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OrbitChartTransitionAnalytic
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_OrbitChartTransitionAnalytic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:01.639892+00:00
-- url     : https://prove2.me/theorems/40ae9688-8080-50c0-8444-93b3106587ba
-- title:
--   Orbit Chart Transition Analytic
-- statement:
--   Definitions and structural lemmas for Orbit Chart Transition Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/OrbitChartTransitionAnalytic.lean

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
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
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan
section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end
end GlobalTheory.CompanionTheory.Ar.PB.WMan


