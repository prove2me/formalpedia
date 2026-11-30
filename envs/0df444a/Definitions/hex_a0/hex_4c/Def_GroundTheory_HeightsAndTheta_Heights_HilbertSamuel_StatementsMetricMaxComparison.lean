-- Prove2me | Definitions.hex_a0.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricMaxComparison
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricMaxComparison
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:30:55.700212+00:00
-- url     : https://prove2.me/theorems/a04cd713-20f5-5d4a-a8ef-bd4f93d9b6e0
-- title:
--   Statements Metric Max Comparison
-- statement:
--   Definitions and structural lemmas for Statements Metric Max Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsMetricMaxComparison.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
def MetricMaxComparison.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (A : HermLine ι), IsSmoothHerm A →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
      A.h z ≤ C * (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) A.a).h z
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


