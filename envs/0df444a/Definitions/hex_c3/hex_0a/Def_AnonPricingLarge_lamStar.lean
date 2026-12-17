-- Prove2me | Definitions.hex_c3.hex_0a.Def_AnonPricingLarge_lamStar
-- name    : AnonPricingLarge_lamStar
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:41:26.1015+00:00
-- url     : https://prove2.me/theorems/c30ac875-d441-57a2-b364-fe2bf15e7822
-- title:
--   $\lambda^*_k(x)=-\ln D_1(x)$: the solution of equation (7)
-- statement:
--   Equation (7) (Lemma 5) determines the first-order statistic of the worst case: $1=x\big(k-\sum_{t\in[0:k-1]}\frac{k-t}{t!}D_1(x)(-\ln D_1(x))^t\big)$ for $x\ge1/k$. With $D_1(x)=e^{-\lambda}$ it reads $\mathbb E[\min(N_\lambda,k)]=1/x$. The left side increases strictly and continuously from $0$ to $k$ as $\lambda$ goes from $0$ to $\infty$, so for every $x>1/k$ there is exactly one $\lambda>0$ solving it; $\lambda^*_k(x)$ is that solution (in Lean the infimum of the solution set, a singleton for $x>1/k$).
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, arXiv:2601.16488v1, Lemma 5, equation (7), p. 14

import Mathlib
import Definitions.hex_51.hex_96.Def_AnonPricingLarge_poissonMinMean

open MeasureTheory
open scoped ENNReal

namespace AnonPricingLarge

/-- **`λ*_k(x) = −ln D_1(x)` of the large-market worst case.** Jin and Li, *Anonymous Pricing in Large Markets*, arXiv:2601.16488v1, Lemma 5, equation (7), p. 14:
"The first-order statistic of the worst case instance is given by the following implicit function:
`1 = x · (k − Σ_{t∈[0:k−1]} ((k−t)/t!) · D_1(x) · (−ln D_1(x))^t)`, `∀ x ≥ 1/k`."

Writing `D_1(x) = e^{−λ}`, (7) reads `E[min(N_λ, k)] = 1/x` with `N_λ ∼ Poisson(λ)`. Since `λ ↦ E[min(N_λ, k)]`
increases strictly and continuously from `0` (at `λ = 0`) to `k` (as `λ → ∞`), for every `x > 1/k` there is
exactly one `λ > 0` solving it. `lamStar k x` is that solution.

**Formalization Note.** Defined as the infimum of the solution set `{λ > 0 : E[min(N_λ, k)] = 1/x}`, which is the
singleton of the solution for `x > 1/k` (the only arguments used). At `x = 1/k` the solution is `λ = +∞`
(`D_1(1/k) = 0`) and the set is empty. The paper never constructs the worst case instance `F*` as an instance; it
is described only through this first-order statistic, which is why the limit objects are defined from (7). -/
noncomputable def lamStar (k : ℕ) (x : ℝ) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ poissonMinMean k l = 1 / x}

end AnonPricingLarge


