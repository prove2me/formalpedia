-- Prove2me | Definitions.hex_20.hex_49.Def_WinningLimitAverage_CyclicThreshold
-- name    : WinningLimitAverage_CyclicThreshold
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:33.676781+00:00
-- url     : https://prove2.me/theorems/20491ba3-a2ed-5e75-a275-e9abd32c9489
-- title:
--   Definition 4.2 ($r$-cyclic-threshold committee) and Definition 4.4 (feasible sequence)
-- statement:
--   **Definition 4.2.** Fix $k\ge2$ and $r\in(0,m)$, and the voter groups $V_1,\dots,V_k$. For $i\in[k]$ let
--   $$\theta_i=1-\exp\Big(\frac{k-i}{k-1}\cdot\frac{2(\ln r-\ln m)}{n}\cdot\frac{n/k}{\lceil n/k\rceil}\Big).$$
--   A tuple $S=(c_1,\dots,c_k)\in[m]^k$ (repetitions allowed) is an **$r$-cyclic-threshold committee** if $s_{v,c_j}\ge\theta_{((i-j)\bmod k)+1}$ for all $i,j\in[k]$ and all $v\in V_i$, where $\bmod$ returns a value in $\{0,\dots,k-1\}$.
--
--   **Definition 4.4.** With $\varepsilon=\frac{k-1}{2k}-\alpha$, $(\pi_1,\dots,\pi_k)\in([0,1]\cap\frac{\mathbb Z}{n})^k$ is a **feasible sequence** if $\pi_1+\dots+\pi_k=1$ and $\pi_2+2\pi_3+\dots+(k-1)\pi_k<(\frac{k-1}{2k}-\varepsilon)k$.
--
--   **Formalization Note** Indices of groups and tuple entries are 0-based (`i j : Fin k` are the paper's $i+1$, $j+1$; $(i-j)\bmod k$ is unchanged); $\theta$ takes the paper's 1-based index. The conditions $k\ge2$ and $0<r<m$ are hypotheses of Lemma 4.3.
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Definition 4.2, printed pp. 19–20, PDF 20–21; Definition 4.4, printed p. 22, PDF 23

import Mathlib
import Definitions.hex_2f.hex_7e.Def_WinningLimitAverage_ScoreModel

namespace WinningLimitAverage

/-- The thresholds of Definition 4.2 (printed p. 19, PDF 20): for `i ∈ [k]`,
`θ_i := 1 − exp((k − i)/(k − 1) · 2(ln r − ln m)/n · (n/k)/⌈n/k⌉)`.

**Formalization Note** `i` is the paper's 1-based index. -/
noncomputable def cyclicTheta (n m k : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  1 - Real.exp (((k : ℝ) - i) / ((k : ℝ) - 1) * (2 * (Real.log r - Real.log m) / n) *
    (((n : ℝ) / k) / (⌈(n : ℝ) / k⌉₊ : ℝ)))

/-- **Definition 4.2** (`r`-cyclic-threshold committee, printed pp. 19–20, PDF 20–21). Fix `k ≥ 2`
and `r ∈ (0, m)`. A tuple `(c_1, …, c_k) ∈ [m]^k` is an `r`-cyclic-threshold committee if for every
`i, j ∈ [k]` and every voter `v ∈ V_i`, `s_{v,c_j} ≥ θ_{((i − j) mod k) + 1}`.

**Formalization Note** The tuple may repeat candidates (footnote 1, PDF 20). Indices are 0-based:
`i j : Fin k` are the paper's `i + 1, j + 1`, which leaves `(i − j) mod k` unchanged; `mod` returns
a value in `{0, …, k − 1}` (`Int.emod`). The conditions `k ≥ 2`, `0 < r < m` are hypotheses of
Lemma 4.3. -/
def IsCyclicThresholdCommittee (n m k : ℕ) (r : ℝ) (s : ScoreMatrix n m) (c : Fin k → Fin m) :
    Prop :=
  ∀ i j : Fin k, ∀ v ∈ voterGroup n k i,
    cyclicTheta n m k r ((((i : ℤ) - (j : ℤ)) % (k : ℤ)).toNat + 1) ≤ s v (c j)

/-- **Definition 4.4** (feasible sequence, printed p. 22, PDF 23). With `ε = (k−1)/(2k) − α`,
`(π_1, …, π_k) ∈ ([0, 1] ∩ ℤ/n)^k` is feasible if `π_1 + ⋯ + π_k = 1` and
`π_2 + 2π_3 + ⋯ + (k − 1)π_k < ((k − 1)/(2k) − ε) k`.

**Formalization Note** 0-based: `π i` is the paper's `π_{i+1}`, whose coefficient is `i`. -/
def IsFeasibleSequence (n k : ℕ) (ε : ℝ) (π : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ π i ∧ π i ≤ 1 ∧ ∃ z : ℤ, π i = (z : ℝ) / n) ∧
    ∑ i, π i = 1 ∧
    ∑ i : Fin k, (i : ℝ) * π i < (((k : ℝ) - 1) / (2 * k) - ε) * k

end WinningLimitAverage


