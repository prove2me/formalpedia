-- Prove2me | Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann
-- name    : AuctionsExperiments_Lehmann
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:45.650694+00:00
-- url     : https://prove2.me/theorems/69dc12ea-c0c0-5831-8564-3ed6a6b1e273
-- title:
--   Online Appendix B.1, p. 1 (PDF 46) — monotone families of maps between signal lattices; affiliation of an experiment
-- statement:
--   For experiments $H^2_\theta\in\Delta(X_2)$ on a measurable lattice $X_2$ and maps $\phi_\theta:X_2\to X_1$ into a measurable lattice $X_1$ ($\theta\in\Theta$), $(\phi_\theta)$ is a **monotone family** if every $\phi_\theta$ is measurable and (1) it is an order embedding on a measurable set $S_\theta$ with $H^2_\theta(S_\theta)=1$: $\phi_\theta(x)\succsim_1\phi_\theta(z)\Rightarrow x\succsim_2 z$ for all $z\in X_2$, $x\in S_\theta$; (2) $\theta\ge\theta'\Rightarrow\phi_\theta(x)\succsim_1\phi_{\theta'}(x)$ for every $x$; (3) the upper closure $\uparrow\phi_\theta(E)$ of the image of every measurable $E\subseteq X_2$ is measurable. A family of densities $h(\cdot\mid\theta)$ on a lattice is **affiliated** if $h(x\wedge x'\mid\theta')\,h(x\vee x'\mid\theta)\ge h(x\mid\theta)\,h(x'\mid\theta')$ for all $x,x'$ and $\theta>\theta'$ in $\Theta$.
-- source:
--   arXiv:2609.21168v1, Online Appendix B.1, p. 1 (PDF 46), footnotes 31-32

import Mathlib

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace AuctionsExperiments

/-! Experiments on measurable lattices (Online Appendix B.1, p. 1 = PDF 46, of
arXiv:2609.21168v1): monotone families of maps between signal spaces, and affiliation of a
family of densities. -/

/-- A monotone family `(ϕ_θ : X₂ → X₁)_{θ ∈ Θ}` relative to the experiment `H₂` (Online Appendix
p. 1): every `ϕ_θ` is measurable and
1. an order embedding on a set of full `H₂_θ`-measure: there is a measurable `S_θ ⊆ X₂` with
   `H₂_θ(S_θ) = 1` (i.e. `H₂_θ(S_θᶜ) = 0`) and `ϕ_θ(x) ≿₁ ϕ_θ(z) ⇒ x ≿₂ z` for all `z ∈ X₂`,
   `x ∈ S_θ`;
2. monotone in `θ`: `θ ≥ θ' ⇒ ϕ_θ(x) ≿₁ ϕ_θ'(x)` for every `x ∈ X₂`;
3. for every measurable `E ⊆ X₂`, the upper closure `↑ϕ_θ(E)` is measurable. -/
def IsMonotoneFamily {X₁ X₂ : Type*} [PartialOrder X₁] [PartialOrder X₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] (Θ : Set ℝ) (H₂ : ℝ → Measure X₂) (φ : ℝ → X₂ → X₁) : Prop :=
  (∀ θ ∈ Θ, Measurable (φ θ)) ∧
  (∀ θ ∈ Θ, ∃ S : Set X₂, MeasurableSet S ∧ H₂ θ Sᶜ = 0 ∧
      ∀ z : X₂, ∀ x ∈ S, φ θ z ≤ φ θ x → z ≤ x) ∧
  (∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' ≤ θ → ∀ x : X₂, φ θ' x ≤ φ θ x) ∧
  (∀ θ ∈ Θ, ∀ E : Set X₂, MeasurableSet E → MeasurableSet (upperClosure (φ θ '' E) : Set X₁))

/-- Affiliation of an experiment with densities `h θ` on a lattice (footnote 32, Online Appendix
p. 1): `h(x ∧ x' | θ') h(x ∨ x' | θ) ≥ h(x | θ) h(x' | θ')` for all `x, x'` and `θ > θ'` in `Θ`. -/
def IsAffiliatedFamily {X : Type*} [Lattice X] (Θ : Set ℝ) (h : ℝ → X → ℝ≥0∞) : Prop :=
  ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ' < θ → ∀ x x' : X, h θ x * h θ' x' ≤ h θ' (x ⊓ x') * h θ (x ⊔ x')

end AuctionsExperiments


