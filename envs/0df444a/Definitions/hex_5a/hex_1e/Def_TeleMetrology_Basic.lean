-- Prove2me | Definitions.hex_5a.hex_1e.Def_TeleMetrology_Basic
-- name    : TeleMetrology_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:26:49.285484+00:00
-- url     : https://prove2.me/theorems/5a1e7995-980c-51db-a767-e5b9d2e8b944
-- title:
--   Fidelity-form QFI (Eq. (1)), real-valued measurements, local unbiasedness and the error variance
-- statement:
--   For a parameter set $\Theta\subseteq\mathbb R$, a point $\theta$ and a function $f(\theta')$ giving the fidelity between the states at $\theta$ and at $\theta'$, the **fidelity-form quantum Fisher information** (Eq. (1)) is
--   $$\mathrm{qfiOf}(\Theta,\theta,f)=\limsup_{\theta'\to\theta,\ \theta'\in\Theta\setminus\{\theta\}}\frac{8\,[1-f(\theta')]}{(\theta'-\theta)^2}\in[0,\infty],$$
--   the paper's $8[1-F(\rho_\theta,\rho_{\theta+d\theta})]/d\theta^2$ with $d\theta=\theta'-\theta\to0$.
--
--   A **real-valued measurement** on a class of states is an affine map $\rho\mapsto\mathrm{law}(\rho)$ from states to Borel probability measures on $\mathbb R$ (equivalently a POVM on $\mathbb R$); its outcome is the estimate. For a family $\rho_{\theta'}$ the estimate is **locally unbiased at $\theta$** if its second moment is finite for $\theta'$ near $\theta$ in $\Theta$, its mean at $\theta$ is $\theta$, and the derivative within $\Theta$ of its mean at $\theta$ is $1$. *SecondMomentContinuous*: $\theta'\mapsto\int x^2\,d\,\mathrm{law}(\rho_{\theta'})$ is continuous within $\Theta$ at $\theta$. The **error variance** is $\mathrm{estVar}=\int(x-\theta)^2\,d\,\mathrm{law}(\rho_\theta)$, which is $\mathrm{Var}(\theta)$ for an estimator unbiased at $\theta$.
--
--   **Formalization Note** The limit $d\theta\to0$ is a limsup so that the QFI is defined for every family; it is the paper's expression whenever the limit exists.
-- source:
--   S. Pirandola and C. Lupo, Ultimate Precision of Adaptive Noise Estimation, arXiv:1609.02160v3, Eq. (1) and the QCRB, p. 2; Eqs. (36), (112), pp. 9, 17

import Mathlib

open Filter Topology MeasureTheory
open scoped ENNReal

/-!
# Fidelity-form quantum Fisher information and real-valued estimators

S. Pirandola and C. Lupo, *Ultimate Precision of Adaptive Noise Estimation*, arXiv:1609.02160v3,
Eq. (1) and the QCRB `Var(θ) ≥ 1/Ī^n_θ`, p. 2 (PDF 2); Eqs. (36), (41)–(42), (112), pp. 9–10, 17.

* `qfiOf Θ θ f`: the paper's QFI `8[1 − F(ρ_θ, ρ_{θ+dθ})]/dθ²` (Eq. (1)), where `f θ'` is the
  fidelity between the state at the base point `θ` and the state at `θ'`. The infinitesimal `dθ`
  is read as the limit `θ' → θ` inside the parameter set `Θ`, `θ' ≠ θ`, taken as a `limsup`
  valued in `[0, ∞]` (it is the paper's expression whenever the limit exists, and it is defined
  without any regularity assumption). With `θ' = θ + dθ`, `(θ' − θ)² = dθ²`.
* `IsRealMeasurementOn IsState law`: a real-valued measurement on the states singled out by
  `IsState`: an affine map from states to Borel probability measures on `ℝ` (the outcome
  distribution; equivalently a POVM on `ℝ`). The outcome is the estimate of `θ`.
* `IsLocallyUnbiased Θ law ρ θ`: the estimator is locally unbiased at `θ` for the family `ρ`:
  its second moment is finite for parameters near `θ`, its mean at `θ` is `θ`, and the
  derivative (within `Θ`) of the mean at `θ` is `1`.
* `SecondMomentContinuous Θ law ρ θ`: the second moment of the outcome is continuous (within
  `Θ`) at `θ`.
* `estVar law ρ θ = ∫ (x − θ)² d(law ρ_θ)`: the error variance of the estimate at `θ` (equal to
  the variance `Var(θ)` when the estimator is unbiased at `θ`).
-/

noncomputable section

namespace TeleMetrology

/-- **Fidelity-form QFI** (Eq. (1), p. 2): `limsup_{θ' → θ, θ' ∈ Θ \ {θ}} 8 (1 − f θ') / (θ' − θ)²`
in `[0, ∞]`, where `f θ'` is the fidelity between the states at `θ` and at `θ'`. -/
def qfiOf (Θ : Set ℝ) (θ : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  limsup (fun θ' => ENNReal.ofReal (8 * (1 - f θ') / (θ' - θ) ^ 2)) (𝓝[Θ \ {θ}] θ)

/-- A **real-valued measurement** on the states `ρ` with `IsState ρ`: every state is sent to a
Borel probability measure on `ℝ` (the distribution of the estimate), affinely in the state
(an affine map from states to probability measures is the same as a POVM on `ℝ`). -/
def IsRealMeasurementOn {κ : Type*} (IsState : Matrix κ κ ℂ → Prop)
    (law : Matrix κ κ ℂ → Measure ℝ) : Prop :=
  (∀ ρ, IsState ρ → IsProbabilityMeasure (law ρ)) ∧
  ∀ ρ σ, IsState ρ → IsState σ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    law ((t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • σ) = ENNReal.ofReal t • law ρ + ENNReal.ofReal (1 - t) • law σ

/-- **Local unbiasedness at `θ`** of the estimate produced by `law` on the family `ρ`: finite
second moments near `θ` (within `Θ`), mean `θ` at `θ`, derivative of the mean equal to `1`. -/
def IsLocallyUnbiased {κ : Type*} (Θ : Set ℝ) (law : Matrix κ κ ℂ → Measure ℝ)
    (ρ : ℝ → Matrix κ κ ℂ) (θ : ℝ) : Prop :=
  (∀ᶠ θ' in 𝓝[Θ] θ, Integrable (fun x : ℝ => x ^ 2) (law (ρ θ'))) ∧
  ∫ x, x ∂(law (ρ θ)) = θ ∧
  HasDerivWithinAt (fun θ' => ∫ x, x ∂(law (ρ θ'))) 1 Θ θ

/-- The second moment `θ' ↦ ∫ x² d(law ρ_θ')` is continuous within `Θ` at `θ`. -/
def SecondMomentContinuous {κ : Type*} (Θ : Set ℝ) (law : Matrix κ κ ℂ → Measure ℝ)
    (ρ : ℝ → Matrix κ κ ℂ) (θ : ℝ) : Prop :=
  ContinuousWithinAt (fun θ' => ∫ x, x ^ 2 ∂(law (ρ θ'))) Θ θ

/-- Error variance `∫ (x − θ)² d(law ρ_θ)` of the estimate at the true value `θ`. -/
def estVar {κ : Type*} (law : Matrix κ κ ℂ → Measure ℝ) (ρ : ℝ → Matrix κ κ ℂ) (θ : ℝ) : ℝ :=
  ∫ x, (x - θ) ^ 2 ∂(law (ρ θ))

end TeleMetrology


