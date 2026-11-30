-- Prove2me | Definitions.hex_0f.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegFixedBallMass
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegFixedBallMass
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T04:05:35.611789+00:00
-- url     : https://prove2.me/theorems/0f8f856f-b936-44ac-baac-f3a78dc631a1
-- title:
--   St Reg Fixed Ball Mass
-- statement:
--   Definitions and structural lemmas for St Reg Fixed Ball Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/StRegFixedBallMass.lean

import Mathlib
import Definitions.hex_d0.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLelongRegularise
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
def RegFixedBallMass.Statement : Prop :=
  ∀ (n d : ℕ) (J : Ideal (MvPolynomial (Fin n) ℂ)) (A : Matrix (Fin (d + 1)) (Fin n) ℂ)
    (u : Fin n → ℂ) (R : ℝ),
    J.IsPrime → ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J) = (d + 1 : ℕ) → IsFiniteProjection J A →
    linForm u ∉ J →
      ∃ M : ℝ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        Integrable (chartDens J A ((Metric.closedBall 0 R).indicator fun _ => 1)
            (vecCons (logReg u ε) fun _ => euclPot)) ∧
          ∫ y, chartDens J A ((Metric.closedBall 0 R).indicator fun _ => 1)
            (vecCons (logReg u ε) fun _ => euclPot) y ≤ M
end
end GroundTheory.Heights₂.Heights


