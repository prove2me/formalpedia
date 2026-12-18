-- Prove2me | Definitions.hex_97.hex_5b.Def_WinningLimitAverage_DiscreteScores
-- name    : WinningLimitAverage_DiscreteScores
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:21.745243+00:00
-- url     : https://prove2.me/theorems/975b8a7b-0a1a-5d6f-a4d2-42d391af818c
-- title:
--   Discretised score vectors $\mathrm{DS}$ and the score summary $B(\beta)$
-- statement:
--   Given $m$ and $n$,
--   $$\mathrm{DS}=\Big\{\beta=(\beta_v)_{v\in[n]}:\ \forall v,\ \beta_v\in\Big\{1-\Big(\frac{2\ln m}{m}\Big)^{\frac{n^2+1}{n^2}\cdot\frac{p}{n^2}}\Big\}_{p\in[n^2]}\Big\},\qquad B(\beta)=\Big(\prod_{v\in[n]}(1-\beta_v)\Big)^{\frac{n-1}{n}}.$$
--
--   **Formalization Note** Powers are real powers (`Real.rpow`); on $\mathrm{DS}$ each factor $1-\beta_v$ is nonnegative for $m\ge1$.
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, proof of Theorem 4.1, Case 2, printed p. 25, PDF 26

import Mathlib

namespace WinningLimitAverage

/-- `2 ln m / m`, the base of the discretisation grid (printed p. 25, PDF 26). -/
noncomputable def dsBase (m : ℕ) : ℝ := 2 * Real.log m / m

/-- The grid levels `1 − (2 ln m / m)^{((n² + 1)/n²) · (p/n²)}`, `p ∈ [n²]` (printed p. 25,
PDF 26). -/
noncomputable def dsLevel (n m p : ℕ) : ℝ :=
  1 - dsBase m ^ (((n : ℝ) ^ 2 + 1) / (n : ℝ) ^ 2 * ((p : ℝ) / (n : ℝ) ^ 2))

/-- The discretised score vectors (printed p. 25, PDF 26):
`DS := {β = (β_v)_{v ∈ [n]} : ∀ v ∈ [n], β_v ∈ {1 − (2 ln m/m)^{(n²+1)/n² · p/n²}}_{p ∈ [n²]}}`. -/
def DS (n m : ℕ) : Set (Fin n → ℝ) :=
  {β | ∀ v, ∃ p : ℕ, 1 ≤ p ∧ p ≤ n ^ 2 ∧ β v = dsLevel n m p}

/-- The score summary `B(β) := (∏_{v ∈ [n]} (1 − β_v))^{(n−1)/n}` (printed p. 25, PDF 26).

**Formalization Note** Real power `Real.rpow`; on `DS` every factor `1 − β_v` is nonnegative. -/
noncomputable def scoreSummary (n : ℕ) (β : Fin n → ℝ) : ℝ :=
  (∏ v, (1 - β v)) ^ (((n : ℝ) - 1) / n)

end WinningLimitAverage


