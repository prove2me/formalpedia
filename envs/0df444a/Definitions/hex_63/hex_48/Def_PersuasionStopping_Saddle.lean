-- Prove2me | Definitions.hex_63.hex_48.Def_PersuasionStopping_Saddle
-- name    : PersuasionStopping_Saddle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:28.524484+00:00
-- url     : https://prove2.me/theorems/6348a2c6-e8b3-59fe-acc8-f649e5a01869
-- title:
--   The saddle function Φ of the dual algorithm (Section B.2)
-- statement:
--   **Saddle function** (Section B.2, p. 34). For a multiplier $\Lambda\in B(T^\circ)$, $b_0\in\mathbb R^\Theta$ and a $\Lambda$-integrable $\beta$, put $b_t=b_0+\int_{s<t}\beta_s\,d\Lambda(s)$. For a càdlàg belief path $\nu$ and $(\mu,\tau)\in D$,
--   $$\Phi(\Lambda,b,\nu,\mu,\tau)=V(\mu,\tau)+\Lambda(\tau)U(\mu,\tau)-\Lambda(0)U(\mu_0,0)-b_\tau\cdot\mu+b_0\cdot\mu_0+\int_{t\in(0,\tau)}(\beta_t\cdot\nu_t-U(\nu_t,t))\,d\Lambda(t).$$
--   `saddleSup` is $\max_{\nu,\mu,\tau}\Phi$ as a supremum in $\overline{\mathbb R}$.
--
--   **Formalization Note.** Named `saddleFn` to keep it apart from the path map $\Phi$ of Lemma 2. The paper's multiplier class $\mathbb L$ is not defined; it is read as $B(T^\circ)$, the multiplier set of Lemma 1 and Theorem 1, and $\beta\in L^1(T)$ as $\Lambda$-integrability, which the definition of $b_t$ needs.
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Appendix B.2, p. 34

import Mathlib
import Definitions.hex_6a.hex_ba.Def_PersuasionStopping_Strategy

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping

/-- The shadow-price path `b_t = b_0 + ∫_{s < t} β_s dΛ(s)` of Section B.2 (p. 34). -/
noncomputable def shadowPath {Θ : Type} (Λ : Measure ℝ) (b0 : Θ → ℝ) (β : ℝ → Θ → ℝ) (t : ℝ) : Θ → ℝ :=
  b0 + fun θ => ∫ s in Iio t, β s θ ∂Λ

namespace Model

variable {Θ : Type} [Fintype Θ] (M : Model Θ)

/-- The saddle function of Section B.2 (p. 34), named `saddleFn` to distinguish it from the path
map `Φ` of Lemma 2:
`Φ(Λ, b, ν, μ, τ) := V(μ, τ) + Λ(τ) U(μ, τ) − Λ(0) U(μ0, 0) − b_τ · μ + b_0 · μ0
  + ∫_{t ∈ (0, τ)} (β_t · ν_t − U(ν_t, t)) dΛ(t)`,
with `b_t = b_0 + ∫_{s < t} β_s dΛ(s)` and `Λ(t) = Λ([0, t))`. -/
noncomputable def saddleFn (Λ : Measure ℝ) (b0 : Θ → ℝ) (β : ℝ → Θ → ℝ) (ν : ℝ → Θ → ℝ)
    (μ : Θ → ℝ) (τ : ℝ) : ℝ :=
  M.V μ τ + cdf Λ τ * M.U μ τ - cdf Λ 0 * M.U M.μ0 0 - shadowPath Λ b0 β τ ⬝ᵥ μ +
    b0 ⬝ᵥ M.μ0 + ∫ t in Ioo 0 τ, (β t ⬝ᵥ ν t - M.U (ν t) t) ∂Λ

/-- Admissible multiplier arguments `(Λ, b)` of the saddle problem: `Λ ∈ B(T°)` (the paper's
`Λ ∈ 𝕃`, read as the multiplier set of Lemma 1), `b_0 ∈ ℝ^Θ`, and `β` integrable against `Λ`
(the paper's `β ∈ L¹(T)`, which the definition of `b_t` needs). -/
def SaddleDual (Λ : Measure ℝ) (β : ℝ → Θ → ℝ) : Prop :=
  M.IsMultiplier Λ ∧ ∀ θ, Integrable (fun s => β s θ) Λ

/-- Admissible primal arguments `(ν, μ, τ)`: `ν ∈ D(T)` a càdlàg path in `Δ(Θ)` and
`(μ, τ) ∈ D = Δ(Θ) × T`. -/
def SaddlePrimal (ν : ℝ → Θ → ℝ) (μ : Θ → ℝ) (τ : ℝ) : Prop :=
  (∀ t ∈ M.T, ν t ∈ stdSimplex ℝ Θ) ∧ IsCadlagOn M.Tbar ν ∧ (μ, τ) ∈ M.D

/-- `max_{ν, μ, τ} Φ(Λ, b, ν, μ, τ)`, as a supremum in `EReal`. -/
noncomputable def saddleSup (Λ : Measure ℝ) (b0 : Θ → ℝ) (β : ℝ → Θ → ℝ) : EReal :=
  ⨆ (ν : ℝ → Θ → ℝ) (μ : Θ → ℝ) (τ : ℝ) (_ : M.SaddlePrimal ν μ τ),
    ((M.saddleFn Λ b0 β ν μ τ : ℝ) : EReal)

end Model

end PersuasionStopping


