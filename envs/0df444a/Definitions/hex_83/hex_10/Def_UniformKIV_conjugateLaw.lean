-- Prove2me | Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
-- name    : UniformKIV_conjugateLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T10:04:27.404219+00:00
-- url     : https://prove2.me/theorems/83101991-206c-50d1-86d9-179d57c454cc
-- title:
--   Mean, covariance, Gaussian density and conjugate (tilted) laws on $\mathbb R^k$
-- statement:
--   Let $\nu$ be a probability law on $\mathbb R^k$ (with enough integrability for the integrals below to make sense).
--
--   1. The **mean vector** is $m(\nu)=\int y\,\nu(dy)\in\mathbb R^k$.
--   2. The **covariance matrix** is $\operatorname{cov}(\nu)_{ij}=\int (y_i-m_i)(y_j-m_j)\,\nu(dy)$.
--   3. For $\beta\in\mathbb R$, the **smoothed covariance** is
--   $$D(\nu,\beta)=\operatorname{cov}(\nu)+\beta^2 I_k ,$$
--   the covariance matrix of $S_n+\beta W$ when $S_n=n^{-1/2}(\xi_1+\dots+\xi_n)$ with $\xi_i$ i.i.d. $\sim\nu$ and $W\sim N(0,I_k)$ independent.
--   4. For a matrix $M$, the **bilinear form** is $\mathrm{quadForm}(M)(u,w)=u^{\mathsf T}Mw$.
--   5. For a positive definite $D$, the **centred Gaussian density** is
--   $$\varphi_D(x)=(2\pi)^{-k/2}(\det D)^{-1/2}\exp\Big(-\tfrac12\,x^{\mathsf T}D^{-1}x\Big).$$
--   6. For $v\in\mathbb R^k$, the **conjugate (exponentially tilted) law** is
--   $$\bar\nu(v)(dy)=\frac{e^{\langle v,y\rangle}}{\int e^{\langle v,z\rangle}\,\nu(dz)}\,\nu(dy).$$
--
--   These are the objects of Zaitsev's §§2–5: conjugate distributions (2.1) and their covariance operators $D_0(h)$, $D(h)=B+D_0(h)$, used for the saddle-point (Cramér) analysis of the densities of smoothed sums.
--
--   **Formalization Note** Vectors live in `EuclideanSpace ℝ (Fin k)`, and matrices act on the underlying coordinate functions via `WithLp.ofLp`. The tilted law is defined with `withDensity` and is a probability measure whenever $e^{\langle v,\cdot\rangle}$ is $\nu$-integrable.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265: conjugate distributions H̄(h) eq. (2.1), p. 250; covariance operators D_0, D = B + D_0 with B = b²I, §3 p. 252 and §4 p. 254; Gaussian density (3.6), p. 253.

import Mathlib

open MeasureTheory
open scoped Matrix

namespace UniformKIV

/-- Mean vector `∫ y dν(y)` of a measure on `ℝ^k`. -/
noncomputable def meanVec {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) :
    EuclideanSpace ℝ (Fin k) :=
  ∫ y, y ∂ν

/-- Covariance matrix `(∫ (y_i - m_i)(y_j - m_j) dν(y))_{ij}` of a measure on `ℝ^k`,
`m` its mean vector. -/
noncomputable def covMat {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∫ y, (y i - meanVec ν i) * (y j - meanVec ν j) ∂ν

/-- Covariance matrix `D = cov(ν) + β² I` of the smoothed normalized sum `S_n + β W`. -/
noncomputable def smoothCov {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (β : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  covMat ν + β ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)

/-- Bilinear form `uᵀ M w` of a matrix on `ℝ^k`. -/
def quadForm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u w : EuclideanSpace ℝ (Fin k)) : ℝ :=
  WithLp.ofLp u ⬝ᵥ (M *ᵥ WithLp.ofLp w)

/-- Density `(2π)^{-k/2} (det D)^{-1/2} exp(-xᵀ D⁻¹ x / 2)` of the centred Gaussian law with
covariance matrix `D`. -/
noncomputable def gaussDens {k : ℕ} (D : Matrix (Fin k) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.exp (-quadForm D⁻¹ x x / 2) / Real.sqrt ((2 * Real.pi) ^ k * D.det)

/-- Conjugate (exponentially tilted) law `ν̄(v)(dy) = e^{⟨v,y⟩} ν(dy) / ∫ e^{⟨v,z⟩} ν(dz)`. -/
noncomputable def tilt {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k)))
    (v : EuclideanSpace ℝ (Fin k)) : Measure (EuclideanSpace ℝ (Fin k)) :=
  ν.withDensity fun y =>
    ENNReal.ofReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν)

end UniformKIV


