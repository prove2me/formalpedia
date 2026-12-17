-- Prove2me | Definitions.hex_68.hex_b0.Def_BKMultiUnit_worstClass
-- name    : BKMultiUnit_worstClass
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:43.723049+00:00
-- url     : https://prove2.me/theorems/68b03d76-380c-5029-98c0-cb69f377ee16
-- title:
--   The class $\mathcal F^*_{(\lambda)}$ of truncated $\lambda$-generalized Pareto distributions
-- statement:
--   **Definition 4.1 (class).** $\mathcal F^*_{(\lambda)}\triangleq\{F_{(\lambda,r)} : r\in[1,(1-\lambda)^{-1/\lambda}]\}$ for $\lambda\in(0,1]$, and $\mathcal F^*_{(0)}\triangleq\mathcal F_{TEXP}$.
--
--   At $\lambda=1$ the upper end $(1-\lambda)^{-1/\lambda}$ is $+\infty$, so the range is $r\ge1$. It is written "$\lambda<1\Rightarrow r\le(1-\lambda)^{-1/\lambda}$", so Lean's $0^{-1}=0$ never enters.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 4.1, p. 15

import Mathlib
import Definitions.hex_05.hex_5c.Def_BKMultiUnit_texpClass
import Definitions.hex_04.hex_87.Def_BKMultiUnit_truncGP

open MeasureTheory

namespace BKMultiUnit

/-- The class `F*_(λ)` of **truncated `λ`-generalized Pareto distributions** (Babaioff, Feng and
Luo, arXiv:2602.11959v1, Definition 4.1, p. 15 (PDF p. 15)):
`F*_(λ) ≜ {F_(λ,r) : r ∈ [1, (1 − λ)^{−1/λ}]}` for `λ ∈ (0, 1]`, and `F*_(0) ≜ F_TEXP`.

Formalization Note. For `λ = 1` the upper end `(1 − λ)^{−1/λ}` is `+∞` (`0^{−1}`), so the range is
`r ≥ 1`; it is encoded as "`λ < 1 → r ≤ (1 − λ)^{−1/λ}`" so that Lean's `0 ^ (−1) = 0` never
enters. For `λ = 0` the class is `texpClass` (`r ∈ [1, e]`, `e = lim_{λ→0}(1 − λ)^{−1/λ}`,
footnote 8). Used for `λ ∈ [0, 1]`. -/
noncomputable def worstClass (lam : ℝ) : Set (Measure ℝ) :=
  if lam = 0 then texpClass
  else {μ | ∃ r : ℝ, 1 ≤ r ∧ (lam < 1 → r ≤ (1 - lam) ^ (-1 / lam)) ∧ μ = truncGP lam r}

end BKMultiUnit


