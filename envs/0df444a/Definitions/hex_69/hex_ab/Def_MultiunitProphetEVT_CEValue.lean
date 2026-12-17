-- Prove2me | Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
-- name    : MultiunitProphetEVT_CEValue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:20.009081+00:00
-- url     : https://prove2.me/theorems/69abd5ae-c3d4-558d-aee1-4dc410c512ff
-- title:
--   The CE heuristic value $V^{ce}(t,j)$ (recursion (8))
-- statement:
--   With $j$ units left and $t$ arrivals to go the certainty-equivalent heuristic accepts an arrival iff it is at least $\tau^{CE}_{t,j}=F^{\leftarrow}(1-j/t)$ (p. 8). Its value satisfies $V^{ce}(0,j)=V^{ce}(t,0)=0$ and
--   $$V^{ce}(t,j)=E[X\,\mathbf 1\{X\ge\tau\}]+V^{ce}(t-1,j-1)P(X\ge\tau)+V^{ce}(t-1,j)P(X<\tau),\qquad \tau=\tau^{CE}_{t,j}.$$
--
--   **Formalization Note** For $j\ge t$ the printed threshold is $F^{\leftarrow}(0)=-\infty$ (or below): every arrival is accepted, written explicitly as $V^{ce}(t,j)=E[X]+V^{ce}(t-1,j-1)$. Section 4 assumes $F$ continuous; every CE theorem carries that hypothesis.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Section 4, eq. (8), p. 8

import Mathlib
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

/-!
# The certainty-equivalent (CE) heuristic value `V^ce(t, j)` (eq. (8))

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Section 4, eq. (8), p. 8 (PDF 8).

**Formalization Note.**
* With `j` units left and `t` arrivals to go the CE heuristic uses the threshold
  `τ^CE_{t,j} = F←(1 − j/t)` and accepts the arrival iff it is at least the threshold; its value
  satisfies (8): `V^ce(t, j) = E[X·1{X ≥ τ}] + V^ce(t−1, j−1) P(X ≥ τ) + V^ce(t−1, j) P(X < τ)`
  with `V^ce(0, j) = V^ce(t, 0) = 0` (product form as for `dpVal`). Section 4 assumes `F`
  continuous, so "at least" and "exceeds" (p. 8) agree; every CE theorem assumes continuity.
* Boundary (trap 10): when `j ≥ t` the printed threshold is `F←(1 − j/t)` with `1 − j/t ≤ 0`,
  i.e. `F←(0) = −∞` at `j = t`: every arrival is accepted. This case is written explicitly as
  `V^ce(t, j) = E[X] + V^ce(t−1, j−1)`; it is the only case `j > t − 1` the paper reaches from
  `(n, k)` with `k ≤ n`. For `j < t` the threshold is `ResAllocGaps.quantile μ (1 − j/t)` with `1 − j/t ∈ (0, 1)`.
-/

open MeasureTheory Set

/-- `V^ce(t, j)`, the CE heuristic's value of eq. (8) (p. 8). -/
noncomputable def ceVal (μ : Measure ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | t + 1, j + 1 =>
      if j + 1 < t + 1 then
        (∫ x in Ici (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ))), x ∂μ) +
          ceVal μ t j * μ.real (Ici (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ)))) +
          ceVal μ t (j + 1) * μ.real (Iio (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ))))
      else (∫ x, x ∂μ) + ceVal μ t j

end MultiunitProphetEVT


