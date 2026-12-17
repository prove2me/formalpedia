-- Prove2me | Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
-- name    : MultiunitProphetEVT_DPValue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:48:48.213426+00:00
-- url     : https://prove2.me/theorems/62cf0412-fbfc-576b-bb3c-125cab348d3c
-- title:
--   Optimal online value $V^{dp}(t,j)$ (DP equation (4))
-- statement:
--   Rewards $X_1,\dots,X_n$ are i.i.d. with law $\mu$; at most $k$ may be accepted, each decision immediate and irrevocable (p. 6). $V^{dp}(t,j)$, the optimal value with $j$ units left and $t$ arrivals to go, is defined by $V^{dp}(0,j)=V^{dp}(t,0)=0$ and
--   $$V^{dp}(t,j)=\sup_{\tau\ge0}\Big\{E[X\,\mathbf 1\{X\ge\tau\}]+V^{dp}(t-1,j-1)\,P(X\ge\tau)+V^{dp}(t-1,j)\,P(X<\tau)\Big\}.$$
--
--   **Formalization Note** The paper's $(E[X\mid X\ge\tau]+V^{dp}(t-1,j-1))P(X\ge\tau)$ is written in product form (same value, defined when $P(X\ge\tau)=0$). The paper's $\max_{\tau\ge0}$ is a real supremum over $[0,\infty)$; with finite mean it is bounded and Lemma 6.2 shows it is attained.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Section 3, eq. (4), p. 6

import Mathlib

namespace MultiunitProphetEVT

/-!
# The optimal online value `V^dp(t, j)` (eq. (4))

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Section 3, eq. (4), p. 6 (PDF 6).

**Formalization Note.**
* The model (p. 6): i.i.d. rewards with law `μ` (a probability measure on `[0, ∞)` in every
  theorem), at most `k` acceptances, immediate irrevocable decisions. `dpVal μ t j` is the
  paper's `V^dp(t, j)`: the value with `j` units left and `t` arrivals to go, computed by the
  DP equation (4) with `V^dp(0, j) = V^dp(t, 0) = 0`.
* The bracket `(E[X | X ≥ τ] + V^dp(t−1, j−1)) P(X ≥ τ)` of (4) is written in its product form
  `E[X·1{X ≥ τ}] + V^dp(t−1, j−1) P(X ≥ τ)`, which is the same number when `P(X ≥ τ) > 0` and
  stays defined when `P(X ≥ τ) = 0`.
* The paper's `max_{τ ≥ 0}` is a real supremum over `τ ∈ [0, ∞)`. The index set is nonempty, and
  when `X` is integrable (assumed or implied in every theorem) the objective is bounded above by
  `E[X] + max(V^dp(t−1, j−1), V^dp(t−1, j))`, so the supremum is the paper's; Lemma 6.2 shows it
  is attained at `τ = V^dp(t−1, j) − V^dp(t−1, j−1)`.
* The recursion is evaluated for every `(t, j)`; the paper uses it for `j ≤ k ≤ n`, `t ≤ n`, and
  every theorem looks only at `V^dp(n, k)` with `k` fixed and `n → ∞` (or at the recursion
  itself, Lemma 6.2).
-/

open MeasureTheory Set

/-- `V^dp(t, j)`, the optimal online value of eq. (4) (p. 6). -/
noncomputable def dpVal (μ : Measure ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | t + 1, j + 1 =>
      ⨆ τ : Ici (0 : ℝ),
        ((∫ x in Ici (τ : ℝ), x ∂μ) + dpVal μ t j * μ.real (Ici (τ : ℝ)) +
          dpVal μ t (j + 1) * μ.real (Iio (τ : ℝ)))

end MultiunitProphetEVT


