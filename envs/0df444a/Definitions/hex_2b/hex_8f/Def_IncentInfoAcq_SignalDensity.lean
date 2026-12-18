-- Prove2me | Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity
-- name    : IncentInfoAcq_SignalDensity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:41.623719+00:00
-- url     : https://prove2.me/theorems/2b8f2e9a-b28f-58e1-af91-2f108c4b4a5b
-- title:
--   Signal density $\varphi$, location-scale density $\phi(x;\theta,\lambda)$ and CDF $\Phi$
-- statement:
--   The noise $\varepsilon$ in the agent's signal $s = \theta + \varepsilon/\lambda$ has a **signal density** $\varphi$: a probability density on $\mathbb R$ that is continuously differentiable, symmetric ($\varphi(-x) = \varphi(x)$) and single-peaked (nonincreasing on $[0,\infty)$). The signal has density $\phi(x;\theta,\lambda) = \lambda\varphi(\lambda(x-\theta))$, and $\Phi(z) = \int_{-\infty}^z \varphi$ is the CDF.
--
--   **Formalization Note** "Supported on an interval" is not a separate clause: a nonnegative even density that is antitone on $[0,\infty)$ is positive exactly on an interval centred at $0$.
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, §2, pp. 7–8; proof of Lemma 2, p. 41

import Mathlib

namespace IncentInfoAcq

/-- **Standardized signal density** `ϕ` of the baseline model (Wu, *Incentivizing Information
Acquisition*, arXiv:2410.13978v5, §2, pp. 7–8): the noise `ε` in the signal `s = θ + ε/λ` has a
probability density `ϕ` that is symmetric, single-peaked (nonincreasing on `[0, ∞)`) and
continuously differentiable.

**Formalization Note** "Supported on an interval (bounded or unbounded)" is not a separate
clause: a nonnegative, even density that is antitone on `[0, ∞)` is positive exactly on an interval
centred at `0`. -/
def IsSignalDensity (ϕ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 ϕ ∧ (∀ x, 0 ≤ ϕ x) ∧ MeasureTheory.Integrable ϕ ∧ (∫ x, ϕ x) = 1 ∧
    (∀ x, ϕ (-x) = ϕ x) ∧ AntitoneOn ϕ (Set.Ici 0)

/-- The signal density `φ(x; θ, λ) = λ ϕ(λ (x − θ))` (arXiv:2410.13978v5, §2, p. 8): the density of
`θ + ε/λ` at `x` (for `λ > 0`). -/
noncomputable def sigDens (ϕ : ℝ → ℝ) (x θ lam : ℝ) : ℝ :=
  lam * ϕ (lam * (x - θ))

/-- The CDF `Φ(z) = ∫_{−∞}^{z} ϕ(y) dy` of the standardized noise (arXiv:2410.13978v5, proof of
Lemma 2, p. 41). -/
noncomputable def cdf (ϕ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ y in Set.Iic z, ϕ y

end IncentInfoAcq


