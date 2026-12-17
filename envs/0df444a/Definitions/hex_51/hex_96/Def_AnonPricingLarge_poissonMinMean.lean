-- Prove2me | Definitions.hex_51.hex_96.Def_AnonPricingLarge_poissonMinMean
-- name    : AnonPricingLarge_poissonMinMean
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:33:03.014373+00:00
-- url     : https://prove2.me/theorems/519604ab-c40b-534f-b40a-8dc0373b3e2a
-- title:
--   $\mathbb E[\min(N_\lambda,k)]$ for $N_\lambda\sim\mathrm{Poisson}(\lambda)$
-- statement:
--   $$\mathbb E[\min(N_\lambda,k)]=k-\sum_{t=0}^{k-1}(k-t)\,e^{-\lambda}\frac{\lambda^t}{t!},$$
--   the bracket of equation (7) with $D_1=e^{-\lambda}$: $k-\sum_{t\in[0:k-1]}\frac{k-t}{t!}D_1(-\ln D_1)^t$.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Lemma 5, equation (7), p. 14

import Mathlib

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **`E[min(N_λ, k)]` for `N_λ ∼ Poisson(λ)`.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Lemma 5, equation (7), p. 14: the bracket
`k − Σ_{t∈[0:k−1]} ((k − t)/t!) · D_1(x) · (−ln D_1(x))^t` with `D_1(x) = e^{−λ}`.

`poissonMinMean k λ = k − Σ_{t<k} (k − t) e^{−λ} λ^t / t!`, which is `E[min(N_λ, k)]`: `min(N, k) = k − (k − N)⁺` and
`E[(k − N)⁺] = Σ_{t<k} (k − t) Pr[N = t]`. -/
noncomputable def poissonMinMean (k : ℕ) (l : ℝ) : ℝ :=
  (k : ℝ) - ∑ t ∈ Finset.range k, ((k : ℝ) - t) * Real.exp (-l) * l ^ t / (Nat.factorial t : ℝ)

end AnonPricingLarge


