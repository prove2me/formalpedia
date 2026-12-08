-- Prove2me | Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T17:23:27.014745+00:00
-- url     : https://prove2.me/theorems/45d74a76-c418-56df-b85f-38433de905e7
-- title:
--   Log Ball Bd
-- statement:
--   Definitions and structural lemmas for Log Ball Bd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBd.lean

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace GlobalTheory.LogMean
def LogBallBd {E : Type} [PseudoMetricSpace E] [MeasureSpace E] (f : E → ℝ) (x₀ : E) (k : ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x ∈ Metric.closedBall x₀ δ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
    IntegrableOn f (Metric.ball x ρ) ∧ ∫ y in Metric.ball x ρ, f y ≤ C * ρ ^ k * (1 + Real.log (1 / ρ))
end GlobalTheory.LogMean


