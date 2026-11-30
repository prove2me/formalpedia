-- Prove2me | Definitions.hex_b3.hex_80.Def_SampQueryLB_LSISampling_AngularLaw
-- name    : SampQueryLB_LSISampling_AngularLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:35:02.930137+00:00
-- url     : https://prove2.me/theorems/b380e367-3bf2-5b34-807a-0ea392ca2eee
-- title:
--   §8.3.2–§8.3.3 — the angular laws $\sigma_\beta$, $\mu_{r,\beta}$ and $\mathrm{LSI}$ for the intrinsic gradient on a sphere
-- statement:
--   Let $\omega_d$ be the uniform probability measure on the unit sphere $S^{d-1}$, $u\in S^{d-1}$ a unit vector, $h_t$ the capped hinge of Definition 8.1 (published in `SampQueryLB_LSISampling_HiddenCap`), and $s_u(\theta)=\sqrt d\,u\cdot\theta$ the latitude of $\theta\in S^{d-1}$.
--
--   1. For $\beta\in[0,1]$ the **angular law of strength $\beta$** is the probability law
--   $$\sigma_\beta(d\theta)\ \propto\ e^{\beta h_t(s_u(\theta))}\,\omega_d(d\theta).$$
--   2. For $r>0$, $\mu_{r,\beta}$ is the law of $r\Theta$ when $\Theta\sim\sigma_\beta$; it is carried by the sphere of radius $r$, and $\mu_{r,0}$ is the uniform law on that sphere.
--   3. A probability measure $\mu$ carried by a sphere centered at the origin satisfies **$\mathrm{LSI}(\alpha)$ for the intrinsic gradient** if
--   $$\mathrm{Ent}_\mu(f^2)\le\frac2\alpha\int\|\nabla_{S}f\|^2\,d\mu$$
--   for every smooth function $f$ on the sphere, where $\nabla_Sf$ is the gradient of $f$ along the sphere.
--
--   Conditionally on $\|x\|=r$, the direction of a sample of $\pi_u$ follows $\sigma_\beta$ with $\beta=\chi(r/\sqrt d)$; the angular log-Sobolev inequality (Lemma 8.14) for $\mu_{r,\beta}$ is the input of the local log-Sobolev inequality (Lemma 8.12).
--
--   **Formalization Note.** $\omega_d$ is the published `SampQueryLB.WarmSLC.sphereUnif d` (normalized surface measure). $\mu_{r,\beta}$ is a measure on $\mathbb R^d$, the image of $\sigma_\beta$ under $\theta\mapsto r\theta$. Smooth functions on the sphere are the restrictions of functions $f\in C^\infty(\mathbb R^d)$, and the intrinsic gradient at $x$ is the tangential part of the Euclidean gradient, $\nabla f(x)-\frac{\langle\nabla f(x),x\rangle}{\|x\|^2}x$, which depends only on the restriction of $f$ to the sphere through $x$.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 74 (PDF p. 77), the paragraph before Lemma 8.14, and p. 77 (PDF p. 80), §8.3.3

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

/-!
# The angular laws on spheres (§8.3.2–§8.3.3)

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813 (held version dated November 3, 2026),
p. 74 and p. 77: the angular law `σ_β` of strength `β`, the law `μ_{r,β}` of `rΘ` for
`Θ ∼ σ_β`, and the log-Sobolev inequality for the intrinsic gradient on the sphere of radius `r`.

`ω_d` is the uniform probability measure on `S^{d-1}`, the published
`SampQueryLB.WarmSLC.sphereUnif d` (normalized surface measure).
-/

namespace SampQueryLB.LSISampling

open MeasureTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

/-- The weight `exp(β h_t(s_u(θ)))` on the unit sphere, with `s_u(θ) = √d u · θ`. -/
def angWeight (ϱ : ℝ → ℝ) (d : ℕ) (t β : ℝ) (u : Point d)
    (θ : Metric.sphere (0 : Point d) 1) : ℝ :=
  Real.exp (β * hinge ϱ t (Real.sqrt d * ⟪u, (θ : Point d)⟫))

/-- The angular law of strength `β`: `σ_β(dθ) ∝ exp(β h_t(s_u(θ))) ω_d(dθ)`. -/
def angLaw (ϱ : ℝ → ℝ) (d : ℕ) (t β : ℝ) (u : Point d) :
    Measure (Metric.sphere (0 : Point d) 1) :=
  (sphereUnif d).withDensity (fun θ =>
    ENNReal.ofReal (angWeight ϱ d t β u θ / ∫ θ', angWeight ϱ d t β u θ' ∂sphereUnif d))

/-- `μ_{r,β}`: the law of `rΘ` when `Θ ∼ σ_β`, a measure on `ℝ^d` carried by the sphere of
radius `r`. -/
def scaledAngLaw (ϱ : ℝ → ℝ) (d : ℕ) (t β r : ℝ) (u : Point d) : Measure (Point d) :=
  (angLaw ϱ d t β u).map (fun θ : Metric.sphere (0 : Point d) 1 => r • (θ : Point d))

/-- The intrinsic (tangential) gradient at `x` on the sphere of radius `‖x‖` of the restriction
of `f`: the projection of `∇f(x)` on the orthogonal complement of `x`. -/
def tangentGrad {d : ℕ} (f : Point d → ℝ) (x : Point d) : Point d :=
  gradient f x - (⟪gradient f x, x⟫ / ‖x‖ ^ 2) • x

/-- `LSI(α)` for a probability measure carried by a sphere centered at the origin, with the
intrinsic gradient: `Ent_μ(f²) ≤ (2/α) ∫ ‖∇_S f‖² dμ` for every smooth function on the sphere,
i.e. every restriction of a function in `C^∞(ℝ^d)`. -/
def SatisfiesLSISphere {d : ℕ} (μ : Measure (Point d)) (α : ℝ) : Prop :=
  ∀ f : Point d → ℝ, ContDiff ℝ ∞ f →
    ent μ (fun x => f x ^ 2) ≤ 2 / α * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂μ

end

end SampQueryLB.LSISampling


