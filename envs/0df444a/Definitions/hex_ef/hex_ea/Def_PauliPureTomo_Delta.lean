-- Prove2me | Definitions.hex_ef.hex_ea.Def_PauliPureTomo_Delta
-- name    : PauliPureTomo_Delta
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:12.54257+00:00
-- url     : https://prove2.me/theorems/efea33ff-b434-5838-bff2-461e40b14c4d
-- title:
--   $|\chi(\theta,\gamma)\rangle$, $\Delta(\theta,\gamma)$ and $f(\theta)=\inf_\gamma\Delta(\theta,\gamma)$
-- statement:
--   Fix $m$-qubit vectors $|\hat\psi_{x0}\rangle,|\hat\psi_{x1}\rangle$ and an $(m+1)$-qubit vector $|\psi_x\rangle$. For $\theta,\gamma\in\mathbb R$ (proof of Lemma 5, pp. 8–10),
--   $$|\chi(\theta,\gamma)\rangle=\cos\theta\,|0\rangle\otimes|\hat\psi_{x0}\rangle+e^{i\gamma}\sin\theta\,|1\rangle\otimes|\hat\psi_{x1}\rangle,\qquad \Delta(\theta,\gamma)=d_F\big(|\chi(\theta,\gamma)\rangle,|\psi_x\rangle\big),$$
--   $g_\theta(\gamma)=\Delta(\theta,\gamma)$, and
--   $$f(\theta)=\inf_{\gamma\in[0,2\pi]}\Delta(\theta,\gamma).$$
--
--   **Formalization Note** The infimum is over the values of $\gamma\mapsto\Delta(\theta,\gamma)\ge0$ on the nonempty interval $[0,2\pi]$, so it is a genuine infimum of a nonempty set bounded below. $\gamma$ ranges over $\mathbb R$ ($\Delta$ is $2\pi$-periodic in $\gamma$).
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, proof of Lemma 5, pp. 8–10

import Mathlib
import Definitions.hex_73.hex_15.Def_PauliPureTomo_condState

/-!
# `|χ(θ,γ)⟩`, `∆(θ,γ)`, `g_θ` and `f`

Grewal, Gupta, He, Sen, Singhal, arXiv:2601.04444v2, proof of Lemma 5 (pp. 8–10).

Given `m`-qubit estimates `ψ̂₀, ψ̂₁` and an `(m+1)`-qubit vector `ψ`:
`|χ(θ,γ)⟩ = cos θ |0⟩|ψ̂₀⟩ + e^{iγ} sin θ |1⟩|ψ̂₁⟩`, `∆(θ,γ) = d_F(|χ(θ,γ)⟩, |ψ⟩)`,
`g_θ(γ) = ∆(θ,γ)` for real `γ` (2π-periodic), and
`f(θ) = inf_{γ ∈ [0,2π]} ∆(θ,γ)`; the infimum is over the nonempty set of values of the
nonnegative function `γ ↦ ∆(θ,γ)` on `[0,2π]`, which is bounded below by `0`.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
noncomputable section

namespace PauliPureTomo

/-- `|χ(θ,γ)⟩ = cos θ |0⟩⊗|ψ̂₀⟩ + e^{iγ} sin θ |1⟩⊗|ψ̂₁⟩`. -/
def chi {m : ℕ} (φ₀ φ₁ : Vec m) (θ γ : ℝ) : Vec (m + 1) :=
  glue (Real.cos θ : ℂ) (Complex.exp (γ * Complex.I) * (Real.sin θ : ℂ)) φ₀ φ₁

/-- `∆(θ,γ) = d_F(|χ(θ,γ)⟩, |ψ⟩)`; `g_θ(γ) = Delta φ₀ φ₁ ψ θ γ`. -/
def Delta {m : ℕ} (φ₀ φ₁ : Vec m) (ψ : Vec (m + 1)) (θ γ : ℝ) : ℝ :=
  dF (chi φ₀ φ₁ θ γ) ψ

/-- `f(θ) = inf_{γ ∈ [0,2π]} ∆(θ,γ)`. -/
def fInf {m : ℕ} (φ₀ φ₁ : Vec m) (ψ : Vec (m + 1)) (θ : ℝ) : ℝ :=
  sInf ((fun γ => Delta φ₀ φ₁ ψ θ γ) '' Set.Icc 0 (2 * Real.pi))

end PauliPureTomo


