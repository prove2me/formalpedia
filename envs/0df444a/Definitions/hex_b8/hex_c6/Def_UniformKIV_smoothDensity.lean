-- Prove2me | Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity
-- name    : UniformKIV_smoothDensity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T09:24:27.293491+00:00
-- url     : https://prove2.me/theorems/b8c60b04-59d6-5f73-bdec-bc9b38cf3aaa
-- title:
--   Density of a Gaussian-smoothed normalised sum $S_n+\beta W$
-- statement:
--   Let $\rho$ be a probability law on $\mathbb R^k$, let $n\ge1$ and $\beta\in\mathbb R$. Put $S_n=n^{-1/2}\sum_{i=1}^n\xi_i$ with $\xi_1,\dots,\xi_n$ i.i.d. $\sim\rho$. The smoothed density is
--
--   $$p_{n,\rho,\beta}(x)=E\,\varphi_\beta(x-S_n)=\int_{(\mathbb R^k)^n}\frac{1}{(\sqrt{2\pi}\,|\beta|)^{k}}\exp\Big(-\frac{\|x-n^{-1/2}(y_1+\dots+y_n)\|^2}{2\beta^2}\Big)\,\rho^{\otimes n}(dy),\qquad x\in\mathbb R^k,$$
--
--   where $\varphi_\beta$ is the density of $N(0,\beta^2I_k)$. For $\beta\ne0$ it is a continuous, strictly positive probability density, and it is the density of $S_n+\beta W$ for $W\sim N(0,I_k)$ independent of $S_n$.
--
--   These are the densities $p(x)$ of the smoothed laws $\bar F=FG$ in Zaitsev's §6. Their ratios $p(x',x_k)/p'(x')$ are the conditional densities of the last coordinate that Lemmas 6.1 and 6.2 compare with a one-dimensional Gaussian density.
--
--   **Formalization Note.** For $\beta=0$ the formula degenerates; every result using it assumes $\beta\ne0$.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, §6, p. 258: the densities p(x), x ∈ R^k, and p'(x'), x' ∈ R^{k-1}, of L(S) and L(S') for the smoothed law F̄ = FG with Gaussian G = N(0, b^2 I), b > 0.

import Mathlib

open MeasureTheory

namespace UniformKIV

/-- Density of `S_n + β W`, where `S_n = n^{-1/2} (ξ_1 + ⋯ + ξ_n)` with `ξ_i` i.i.d. `∼ ρ` and
`W ∼ N(0, I_k)` independent: the convolution of the law of `S_n` with the Gaussian density of
covariance `β² I_k`, evaluated at `x`. -/
noncomputable def smoothDensity {k : ℕ} (n : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k))) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ y, (Real.sqrt (2 * Real.pi) * |β|)⁻¹ ^ k *
      Real.exp (-‖x - (Real.sqrt n)⁻¹ • ∑ i, y i‖ ^ 2 / (2 * β ^ 2))
    ∂(Measure.pi fun _ : Fin n => ρ)

end UniformKIV


