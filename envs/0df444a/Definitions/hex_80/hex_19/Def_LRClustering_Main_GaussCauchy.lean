-- Prove2me | Definitions.hex_80.hex_19.Def_LRClustering_Main_GaussCauchy
-- name    : LRClustering_Main_GaussCauchy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T02:55:49.708296+00:00
-- url     : https://prove2.me/theorems/8019b040-6d06-5a17-afca-e08043221557
-- title:
--   The Gaussian-damped Cauchy integral of Lemma 1 and its limit (both sides of Eq. (50))
-- statement:
--   For $E\in\mathbb R$, $\alpha>0$, $T\in\mathbb R$ and $z\in\mathbb C$, define the truncated integral
--   $$F_T(z)=\frac1{2\pi i}\int_{-T}^{T}\frac{e^{iEt}e^{-\alpha t^2}}{t-z}\,dt$$
--   and the limit expression
--   $$F(z)=\frac1{2\sqrt{\pi\alpha}}\int_0^\infty e^{iwz}e^{-(w-E)^2/(4\alpha)}\,dw .$$
--   These are the left and right sides of Eq. (50). For $\operatorname{Im}z>0$ the first integrand is continuous on $\mathbb R$. For $\operatorname{Im}z\ge0$ the second is dominated by the Gaussian $e^{-(w-E)^2/(4\alpha)}$, so both integrals are genuine.
--
--   **Formalization Note** $\int_{-T}^{T}$ is the interval integral `∫ t in (-T)..T`, and $\int_0^\infty$ is the Bochner integral over `Set.Ioi 0`.
-- source:
--   Nachtergaele, Sims, Lieb-Robinson Bounds and the Exponential Clustering Theorem, arXiv:math-ph/0506030v3, Lemma 1, p. 9, Eq. (50)

import Mathlib

/-!
# The Gaussian-damped Cauchy integral of Lemma 1

Nachtergaele and Sims, arXiv:math-ph/0506030v3, Lemma 1, p. 9, Eq. (50).
-/

noncomputable section

namespace LRClustering.Main

/-- The truncated Gaussian-damped Cauchy integral on the left of Eq. (50) (p. 9):
`(1/(2πi)) ∫_{−T}^{T} e^{iEt} e^{−αt²} / (t − z) dt`, for `E ∈ ℝ`, `α > 0`, `T > 0` and
`Im z > 0` (then `t − z ≠ 0` on the real axis and the integrand is continuous). -/
def gaussCauchyTrunc (E α : ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) *
    ∫ t in (-T)..T, Complex.exp (Complex.I * E * t) * Real.exp (-(α * t ^ 2)) / ((t : ℂ) - z)

/-- The right-hand side of Eq. (50) (p. 9): `(1/(2√(πα))) ∫_0^∞ e^{iwz} e^{−(w−E)²/(4α)} dw`.
For `Im z > 0` (or `Im z ≥ 0`) the integrand is bounded by the Gaussian `e^{−(w−E)²/(4α)}`, so the
integral converges absolutely. -/
def gaussCauchyLimit (E α : ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * Real.sqrt (Real.pi * α)) : ℝ) *
    ∫ w in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * w * z) * Real.exp (-((w - E) ^ 2 / (4 * α)))

end LRClustering.Main


