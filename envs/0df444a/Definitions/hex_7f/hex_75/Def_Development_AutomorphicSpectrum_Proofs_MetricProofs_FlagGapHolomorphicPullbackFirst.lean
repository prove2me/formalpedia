-- Prove2me | Definitions.hex_7f.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFirst
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFirst
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:04:29.264014+00:00
-- url     : https://prove2.me/theorems/7f75d31d-cd6e-51ba-85fc-c385897340a1
-- title:
--   Flag Gap Holomorphic Pullback First
-- statement:
--   Definitions and structural lemmas for Flag Gap Holomorphic Pullback First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFirst.lean

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.CWeight
section Calc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
def SmMat (M : E → Matrix (Fin N) (Fin N) ℂ) (w : E) : Prop :=
  ∀ a b, ContDiffAt ℝ ∞ (fun u => M u a b) w
end Calc
section Chart
variable {e n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
end Chart
end GlobalTheory.CompanionTheory.Ar.PB.CWeight


