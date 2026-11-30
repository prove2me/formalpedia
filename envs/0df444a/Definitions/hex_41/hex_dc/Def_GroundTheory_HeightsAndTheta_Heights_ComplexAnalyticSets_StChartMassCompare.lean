-- Prove2me | Definitions.hex_41.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompare
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompare
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T23:46:33.993939+00:00
-- url     : https://prove2.me/theorems/41dc39fa-2f59-48e8-8c4c-b9bb79475c33
-- title:
--   St Chart Mass Compare
-- statement:
--   Definitions and structural lemmas for St Chart Mass Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StChartMassCompare.lean

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsArea
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory ComplexSets
open scoped ENNReal
noncomputable section
def ChartMassCompare.Statement : Prop :=
  ∀ (n d : ℕ) (J : Ideal (MvPolynomial (Fin n) ℂ)) (A : Matrix (Fin d) (Fin n) ℂ)
    (φ : Fin d → (Fin n → ℂ) → ℝ) (R : ℝ),
    J.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = d → IsFiniteProjection J A →
    (∀ k, SmoothNear (zeroSet J) (φ k)) →
      ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ g : (Fin n → ℂ) → ℝ, Measurable g →
        ∫⁻ y, ‖chartAbsDens J A ((Metric.closedBall 0 R).indicator g) φ y‖ₑ ≤
          K * ∫⁻ z in zeroSetEuc J ∩ {z | WithLp.ofLp z ∈ Metric.closedBall (0 : Fin n → ℂ) R},
            ‖g (WithLp.ofLp z)‖ₑ ∂(μH[((2 * d : ℕ) : ℝ)])
end
end GroundTheory.Heights₂.Heights


