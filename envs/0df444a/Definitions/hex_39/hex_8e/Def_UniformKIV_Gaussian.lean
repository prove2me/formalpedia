-- Prove2me | Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
-- name    : UniformKIV_Gaussian
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:02:17.086698+00:00
-- url     : https://prove2.me/theorems/398e4194-56ff-50bc-b201-8568872f5271
-- title:
--   Gaussian elements with given covariance, Gaussian multipliers, upper quantiles
-- statement:
--   1. A probability measure $\nu$ on a real Hilbert space $E$ is **centred Gaussian with covariance $C$** if for every $h\in E$ the law of $\langle\cdot,h\rangle$ under $\nu$ is $N(0,\langle h,Ch\rangle)$.
--   2. **Multiplier law** `multLaw n`: the law of an $n\times n$ array $(h_{ij})$ of i.i.d. standard normal variables (Algorithm 2).
--   3. **Upper quantile**: for a law $\nu$ on $\mathbb R$ and $\chi\in(0,1)$, $\inf\{t\ge0:\nu(t,\infty)\le\chi\}$.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Sections 2.3 and 3.1, pp. 10, 14–15

import Mathlib

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-!
# Gaussian random elements of a Hilbert space, Gaussian multipliers, upper quantiles

Lob, Singh and Vijaykumar, *Uniform inference for kernel instrumental variable regression*,
arXiv:2511.21603v3: "a Gaussian random element `Z ∈ H_x` with covariance `Σ`" (Theorem 2, p. 18,
PDF 18; Proposition 2, p. 21, PDF 21), the i.i.d. standard Gaussian multipliers `h_ij` of the
bootstrap (p. 15, PDF 15; Proposition A.1, p. 29, PDF 29), and the quantile `t̂_χ` defined by
`P(‖B‖ > t̂_χ | D) = χ` (Theorem 1, p. 16, PDF 16).

**Formalization Note.**
* `IsGaussianWithCov ν C`: `ν` is a probability measure on the Hilbert space `E` (its Borel
  σ-algebra) under which every coordinate `x ↦ ⟪x, h⟫` is a centred real Gaussian with variance
  `⟪h, C h⟫` — the law of a centred Gaussian random element with covariance operator `C`
  (`⟪h, C h⟫ ≥ 0` for a covariance operator; `Real.toNNReal` only casts it).
* `multLaw n` is the law of the `n × n` matrix `(h_ij)` of i.i.d. standard Gaussians.
* `upperQuantile ν χ = inf {t ≥ 0 : ν(t, ∞) ≤ χ}` for the law `ν` of a nonnegative statistic.
  When the law is continuous (the bootstrap norm `‖B‖` given the data is the norm of a
  nondegenerate finite-dimensional Gaussian), this is the solution `t` of `ν(t, ∞) = χ` used in
  Theorem 1; when `B = 0` (all bootstrap summands equal) no solution exists and the value is `0`.
  The set is nonempty for `χ > 0` and a probability law (`ν(t, ∞) → 0`), and bounded below by `0`.
-/

/-- A centred Gaussian law on the Hilbert space `E` with covariance operator `C`: every
one-dimensional projection `⟪·, h⟫` is `N(0, ⟪h, C h⟫)`. -/
def IsGaussianWithCov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) (C : E →L[ℝ] E) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ h : E, ν.map (fun x => ⟪x, h⟫_ℝ) = gaussianReal 0 (⟪h, C h⟫_ℝ).toNNReal

/-- The law of the `n × n` matrix of i.i.d. standard Gaussian multipliers `h_ij` (p. 15). -/
noncomputable def multLaw (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1))

/-- The upper `χ`-quantile `inf {t ≥ 0 : ν(t, ∞) ≤ χ}` of the law `ν` of a nonnegative
statistic (Theorem 1, p. 16: `t̂_χ` with `P(‖B‖ > t̂_χ | D) = χ`). -/
noncomputable def upperQuantile (ν : Measure ℝ) (χ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (ν (Set.Ioi t)).toReal ≤ χ}

end UniformKIV


