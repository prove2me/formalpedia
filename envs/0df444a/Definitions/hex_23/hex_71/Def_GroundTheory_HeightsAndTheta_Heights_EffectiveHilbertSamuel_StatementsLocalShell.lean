-- Prove2me | Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:41:03.671846+00:00
-- url     : https://prove2.me/theorems/23715e82-aa88-58dc-ad9c-c9dd0e89e25c
-- title:
--   Statements Local Shell
-- statement:
--   Definitions and structural lemmas for Statements Local Shell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsLocalShell.lean

import Mathlib
import Definitions.hex_33.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_ObjectsExtDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
noncomputable section
def LocalShell.Statement : Prop :=
  ∀ (D : ℕ), 1 ≤ D → ∀ (V : Set (Fin D → ℂ)) (z₀ : Fin D → ℂ) (w : (Fin D → ℂ) → Fin D → ℂ)
    (F σ : (Fin D → ℂ) → ℝ), IsOpen V → z₀ ∈ V → AnalyticOnNhd ℂ w V → w z₀ = 0 →
    LinearMap.det (fderiv ℂ w z₀ : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ)) ≠ 0 →
    ContinuousOn F V → (∀ z ∈ V, 0 ≤ F z) → ContinuousOn σ V → (∀ z ∈ V, 0 < σ z) →
    (∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ z ∈ V, δ ≤ dist z z₀ → η ≤ (∑ i, ‖w z i‖ ^ 2) * σ z) →
    Tendsto (fun ε : ℝ => ∫⁻ z in V, ENNReal.ofReal (F z * (((∑ i, ‖w z i‖ ^ 2) * σ z) ^ D)⁻¹ *
        extShell ε ((∑ i, ‖w z i‖ ^ 2) * σ z)))
      (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (F z₀ / σ z₀ ^ D /
        ‖LinearMap.det (fderiv ℂ w z₀ : (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ))‖ ^ 2 *
        (Real.pi ^ D / ((D - 1).factorial : ℝ)) * Real.log 2)))
end
end GroundTheory.Heights₂.Heights.EffectiveHS


