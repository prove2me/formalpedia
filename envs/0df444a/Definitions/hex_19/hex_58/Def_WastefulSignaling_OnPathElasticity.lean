-- Prove2me | Definitions.hex_19.hex_58.Def_WastefulSignaling_OnPathElasticity
-- name    : WastefulSignaling_OnPathElasticity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:33.764163+00:00
-- url     : https://prove2.me/theorems/19582684-c821-5514-b1f1-42ca060f8085
-- title:
--   On-path cost elasticity for general costs
-- statement:
--   For non-multiplicative costs, assume additionally that $C(a,\theta)$ is differentiable in $\theta$ with $C_\theta$ continuous (`CostThetaRegular`). Given a separating $A$, the **on-path cost elasticity** is $\tilde\sigma_A(\theta)=-\theta C_\theta(A(\theta),\theta)/C(A(\theta),\theta)$.
--
--   **Formalization Note** $C_\theta$ is taken on $\mathbb R_{\ge0}\times(0,\bar\theta\rangle$, within $(0,\bar\theta\rangle$.
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Appendix C, p. 21 (PDF p. 22)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1

open Set
open scoped ENNReal

namespace WastefulSignaling

/-!
# On-path cost elasticity (general costs)

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Appendix C, p. 21
(PDF p. 22).

**Formalization Note.**
* `CostThetaRegular θ̄ C` is the extra assumption of Appendix C for non-multiplicative costs:
  `C(a, θ)` is differentiable in `θ` with `C_θ` continuous, on `ℝ≥0 × (0, θ̄⟩` (where `C` is
  finite); the derivative is taken within `(0, θ̄⟩` (one-sided at `θ = θ̄ < ∞`).
* `onPathElasticity C A θ = −θ C_θ(A(θ), θ)/C(A(θ), θ)`, where `C_θ(a, θ)` is the derivative of
  `t ↦ C(a, t)` at `t = θ` with `a = A(θ)` held fixed. It is only used at interior types.
-/

/-- Appendix C (p. 21): `C(a, θ)` is differentiable in `θ` with `C_θ` continuous. -/
def CostThetaRegular (θbar : ℝ≥0∞) (C : ℝ → ℝ → ℝ≥0∞) : Prop :=
  (∀ a, 0 ≤ a → ∀ θ ∈ posTypes θbar,
      DifferentiableWithinAt ℝ (fun t => (C a t).toReal) (posTypes θbar) θ) ∧
  ContinuousOn (fun p : ℝ × ℝ => derivWithin (fun t => (C p.1 t).toReal) (posTypes θbar) p.2)
    (Ici 0 ×ˢ posTypes θbar)

/-- The on-path cost elasticity `σ̃_A(θ) = −θ C_θ(A(θ), θ)/C(A(θ), θ)` (p. 21). -/
noncomputable def onPathElasticity (C : ℝ → ℝ → ℝ≥0∞) (A : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(θ * deriv (fun t => (C (A θ) t).toReal) θ / (C (A θ) θ).toReal)

end WastefulSignaling


