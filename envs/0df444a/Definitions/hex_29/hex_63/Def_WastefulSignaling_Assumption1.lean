-- Prove2me | Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
-- name    : WastefulSignaling_Assumption1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:16:29.958348+00:00
-- url     : https://prove2.me/theorems/2963ce1f-eea1-5f2a-bcfa-a7712fc59bfe
-- title:
--   Type space and Assumption 1
-- statement:
--   An agent has type $\theta\in\Theta=[0,\bar\theta\rangle$ with $0<\bar\theta\le\infty$ ($[0,\bar\theta]$ if $\bar\theta<\infty$, $[0,\infty)$ if $\bar\theta=\infty$), chooses an action $a\ge0$, and receives $V(\hat\theta)-C(a,\theta)$ when believed to be type $\hat\theta$.
--
--   **Assumption 1.** (1) $V:\Theta\to\mathbb R_{\ge0}$ is continuous with $V(0)=0$, and continuously differentiable on $(0,\bar\theta)$ with $V'>0$. (2) On $\mathbb R_{\ge0}\times(0,\bar\theta\rangle$, $C$ is finite and continuous with $C(0,\theta)=0$; on $\mathbb R_{>0}\times(0,\bar\theta\rangle$, $C$ is differentiable in $a$ with $C_a>0$, and $C_a$ is continuously differentiable with $C_{a\theta}<0$; $C(a,\theta)\to\infty$ as $a\to\infty$ for each $\theta>0$; and $C(a,0)=\lim_{\theta\to0}C(a,\theta)\in[0,\infty]$.
--
--   **Formalization Note** $\bar\theta:\mathbb R_{\ge0}^\infty$; `typeSpace`, `posTypes` $=(0,\bar\theta\rangle$, `interiorTypes` $=(0,\bar\theta)$. $C$ is $\mathbb R_{\ge0}^\infty$-valued; $C_a$ is `costDerivA`, the derivative of the real part in $a$; $C_{a\theta}$ is the derivative in $\theta$ within $(0,\bar\theta\rangle$. The model's $0<\bar\theta$ is bundled in `Assumption1`.
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Section 2 and Assumption 1, pp. 3–4 (PDF pp. 4–5)

import Mathlib

open Set Filter Topology
open scoped ENNReal

namespace WastefulSignaling

/-!
# Type space and Assumption 1

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Section 2, Assumption 1,
pp. 3–4 (PDF pp. 4–5).

An agent has type `θ ∈ Θ := [0, θ̄⟩`, `0 < θ̄ ≤ ∞`, where `[0, x⟩` is `[0, x]` for `x < ∞` and
`[0, ∞)` for `x = ∞` (footnote 2). She chooses an action `a ∈ ℝ≥0`, an observer forms a belief
`θ̂ ∈ Θ`, and her payoff is `V(θ̂) − C(a, θ)`.

**Formalization Note.**
* `θ̄ : ℝ≥0∞`; `Θ = typeSpace θ̄ = {θ : ℝ | 0 ≤ θ ∧ ofReal θ ≤ θ̄}`, which is `[0, θ̄]` for finite
  `θ̄` and `[0, ∞)` for `θ̄ = ∞`. `posTypes θ̄ = (0, θ̄⟩` and `interiorTypes θ̄ = (0, θ̄)`.
* Actions are real numbers `a` with `0 ≤ a`; the benefit `V : ℝ → ℝ` and the cost
  `C : ℝ → ℝ → ℝ≥0∞` are only ever evaluated on `Θ` and on `a ≥ 0` (their other values are
  irrelevant). The cost takes values in `ℝ≥0 ∪ {∞}` as on p. 3.
* `C_a(a, θ)` is `costDerivA C a θ`, the derivative of `a ↦ (C a θ).toReal`; Assumption 1 only
  uses it for `a > 0, θ ∈ (0, θ̄⟩`, where `C` is finite. The cross partial `C_{aθ}` is the
  derivative in `θ` of `C_a`, taken within `(0, θ̄⟩` (one-sided at `θ = θ̄ < ∞`).
* "`C_a` is continuously differentiable on `ℝ>0 × (0, θ̄⟩`" is `ContDiffOn ℝ 1` of
  `(a, θ) ↦ C_a(a, θ)` on that set. "`V` is continuously differentiable on `(0, θ̄)` with
  `V' > 0`" is `ContDiffOn ℝ 1 V` on the open interval with `0 < deriv V θ`.
* The model's standing requirement `0 < θ̄` is bundled into `Assumption1`.
-/

/-- The type space `Θ = [0, θ̄⟩` (p. 3 and footnote 2). -/
def typeSpace (θbar : ℝ≥0∞) : Set ℝ := {θ | 0 ≤ θ ∧ ENNReal.ofReal θ ≤ θbar}

/-- The positive types `(0, θ̄⟩` (the types for which the waste ratio is defined). -/
def posTypes (θbar : ℝ≥0∞) : Set ℝ := {θ | 0 < θ ∧ ENNReal.ofReal θ ≤ θbar}

/-- The interior types `(0, θ̄)`. -/
def interiorTypes (θbar : ℝ≥0∞) : Set ℝ := {θ | 0 < θ ∧ ENNReal.ofReal θ < θbar}

/-- The marginal cost `C_a(a, θ)`: the derivative in the action of the (finite) cost. -/
noncomputable def costDerivA (C : ℝ → ℝ → ℝ≥0∞) (a θ : ℝ) : ℝ :=
  deriv (fun a' => (C a' θ).toReal) a

/-- Assumption 1, part 1 (p. 3): `V : Θ → ℝ≥0` is continuous with `V(0) = 0`, and on the interior
`(0, θ̄)` it is continuously differentiable with `V' > 0`. -/
def BenefitAssumption (θbar : ℝ≥0∞) (V : ℝ → ℝ) : Prop :=
  (∀ θ ∈ typeSpace θbar, 0 ≤ V θ) ∧
  ContinuousOn V (typeSpace θbar) ∧
  V 0 = 0 ∧
  ContDiffOn ℝ 1 V (interiorTypes θbar) ∧
  ∀ θ ∈ interiorTypes θbar, 0 < deriv V θ

/-- Assumption 1, part 2 (p. 4): on `ℝ≥0 × (0, θ̄⟩`, `C` is finite and continuous with
`C(0, θ) = 0`; on `ℝ>0 × (0, θ̄⟩`, `C` is differentiable in `a` with `C_a > 0`, and `C_a` is
continuously differentiable with `C_{aθ} < 0`; for each `θ > 0`, `C(a, θ) → ∞` as `a → ∞`; and
the lowest type has `C(a, 0) = lim_{θ → 0} C(a, θ)` for all `a`. -/
def CostAssumption (θbar : ℝ≥0∞) (C : ℝ → ℝ → ℝ≥0∞) : Prop :=
  (∀ a, 0 ≤ a → ∀ θ ∈ posTypes θbar, C a θ ≠ ⊤) ∧
  ContinuousOn (fun p : ℝ × ℝ => (C p.1 p.2).toReal) (Ici 0 ×ˢ posTypes θbar) ∧
  (∀ θ ∈ posTypes θbar, C 0 θ = 0) ∧
  (∀ a, 0 < a → ∀ θ ∈ posTypes θbar,
      DifferentiableAt ℝ (fun a' => (C a' θ).toReal) a ∧ 0 < costDerivA C a θ) ∧
  ContDiffOn ℝ 1 (fun p : ℝ × ℝ => costDerivA C p.1 p.2) (Ioi 0 ×ˢ posTypes θbar) ∧
  (∀ a, 0 < a → ∀ θ ∈ posTypes θbar,
      derivWithin (fun t => costDerivA C a t) (posTypes θbar) θ < 0) ∧
  (∀ θ ∈ posTypes θbar, Tendsto (fun a => C a θ) atTop (𝓝 ⊤)) ∧
  (∀ a, 0 ≤ a → Tendsto (fun θ => C a θ) (𝓝[>] 0) (𝓝 (C a 0)))

/-- Assumption 1 (pp. 3–4) for the environment `(θ̄, V, C)`, together with the model's standing
requirement `0 < θ̄` (p. 3). -/
def Assumption1 (θbar : ℝ≥0∞) (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞) : Prop :=
  0 < θbar ∧ BenefitAssumption θbar V ∧ CostAssumption θbar C

end WastefulSignaling


