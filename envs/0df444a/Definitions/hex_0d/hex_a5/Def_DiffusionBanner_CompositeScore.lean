-- Prove2me | Definitions.hex_0d.hex_a5.Def_DiffusionBanner_CompositeScore
-- name    : DiffusionBanner_CompositeScore
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:13.698195+00:00
-- url     : https://prove2.me/theorems/0da5b8bd-f0d1-5d72-bbe8-7a73749b149c
-- title:
--   The n-agent composite score, Eqs. (10)–(11), and its normalized weights
-- statement:
--   Indices are 1-based as in the paper. Bids $b_1\ge\dots\ge b_n$; conditional scores $S_i = s(x\mid c,c_{1:i})$ ($1\le i\le n$, $S_1=s(x\mid c,c_1)$) in a real vector space; weights $w^{(1)},\dots,w^{(n-1)}$.
--
--   1. **Normalized bids** (p. 25): $b_j^{(0)}=b_j$, $b_j^{(i)} = b_j^{(i-1)}\big/\sum_{k=1}^{n-i+1} b_k^{(i-1)}$.
--   2. **Normalized weights** (p. 25): $w^{(i)} = \frac{n-i+1}{n-i}\sum_{j=1}^{n-i} b_j^{(i)} - 1$, $1\le i\le n-1$ (for $n=2$: $2b_1/(b_1+b_2)-1$, the weight of (5)).
--   3. **Recursion** (10)–(11) with weights $w$: $s^{(1:1)} = S_1$ and $s^{(1:i)} = (1-w^{(n-i+1)})\,S_i + w^{(n-i+1)}\,s^{(1:i-1)}$ for $2\le i\le n$; the composite score is $s^{(1:n)}$ (Eq. (10) is the case $i=n$).
--   4. The paper's composite score is the recursion with the normalized weights of item 2.
--
--   **Formalization Note** Eqs. (6), (10)–(11) write $s(x\mid c,c_{1:i})$ without the time index; it is read as $s_t$ (the same object as in (5)). The recursion is defined for arbitrary real weights; the value at $i=0$ is a junk value never used. Denominators vanish only for zero bids, where Lean's $x/0=0$ is a junk value.
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Appendix B, Eqs. (10)-(11), p. 25 (main text Eq. (6), p. 10)

import Mathlib

namespace DiffusionBanner

/-!
# The n-agent composite score, Eqs. (10)–(11), and its normalized weights

Sun, Huang, Zhu, Daras and Daskalakis, *Diffusion Based Auctions for Multi-Winner Banner Ads*,
arXiv:2610.14473v1, Appendix B (p. 25); main text Eq. (6) (p. 10).

**Formalization Note.**
* The paper's 1-based indices are kept: bids `b : ℕ → ℝ` with `b 1 ≥ b 2 ≥ … ≥ b n` (only
  `b 1, …, b n` are used), conditional scores `S : ℕ → E` with `S i = s(x | c, c_{1:i})` for
  `1 ≤ i ≤ n` (`S 1 = s(x | c, c_1)`), weights `w : ℕ → ℝ` with `w i = w⁽ⁱ⁾`, `1 ≤ i ≤ n − 1`.
* Scores at a fixed image `x` and time `t` are elements of a real module `E`. Eqs. (6), (10)–(11)
  write `s(x | c, c_{1:i})` without the time index; it is read as `s_t` (the same object as in (5)).
* `compositeScoreAux n w S i` is `s_t^{(1:i)}(x)` of the recursion (11):
  `s^{(1:1)} = S 1`, `s^{(1:i)} = (1 − w^{(n−i+1)}) S i + w^{(n−i+1)} s^{(1:i−1)}` for `2 ≤ i ≤ n`;
  at `i = n` this is (10). The value at `i = 0` (no agent) is the junk value `0` and is never used.
  For `i ≤ n` the natural-number expression `n + 1 - i` equals `n − i + 1` with no truncation.
* The recursion and the closed form (12) hold for arbitrary real weights; the paper's weights are
  `normalizedWeight n b`, and `bidCompositeScore n b S` is the paper's `s_t^{(1:n)}(x)`.
* `normalizedBid n b i j = b_j^{(i)}`: `b_j^{(0)} = b_j`,
  `b_j^{(i)} = b_j^{(i−1)} / Σ_{k=1}^{n−i+1} b_k^{(i−1)}`; and
  `normalizedWeight n b i = w^{(i)} = ((n−i+1)/(n−i)) Σ_{j=1}^{n−i} b_j^{(i)} − 1` (rendered PDF
  p. 25: the large parentheses enclose the whole expression including `− 1`). For `n = 2` this is
  `2 b_1/(b_1+b_2) − 1`, Eq. (5)'s weight. Denominators vanish only for zero bids (or at
  `i = n`, outside the paper's range `1 ≤ i ≤ n − 1`), where Lean's `x / 0 = 0` is a junk value.
-/

open Finset

/-- The recursively normalized bids `b_j^{(i)}` of Appendix B (p. 25). -/
noncomputable def normalizedBid (n : ℕ) (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => b j
  | i + 1, j => normalizedBid n b i j / ∑ k ∈ Icc 1 (n + 1 - (i + 1)), normalizedBid n b i k

/-- The normalized weight `w^{(i)} = ((n−i+1)/(n−i)) Σ_{j=1}^{n−i} b_j^{(i)} − 1` of Appendix B
(p. 25), for `1 ≤ i ≤ n − 1`. -/
noncomputable def normalizedWeight (n : ℕ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((n : ℝ) - i + 1) / ((n : ℝ) - i) * ∑ j ∈ Icc 1 (n - i), normalizedBid n b i j - 1

/-- The composite scores `s_t^{(1:i)}(x)` of the recursion (10)–(11) with weights `w`:
`s^{(1:1)} = S 1` and `s^{(1:i)} = (1 − w^{(n−i+1)}) S i + w^{(n−i+1)} s^{(1:i−1)}`. -/
noncomputable def compositeScoreAux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (w : ℕ → ℝ) (S : ℕ → E) : ℕ → E
  | 0 => 0
  | 1 => S 1
  | i + 2 => (1 - w (n + 1 - (i + 2))) • S (i + 2) + w (n + 1 - (i + 2)) • compositeScoreAux n w S (i + 1)

/-- The composite score `s_t^{(1:n)}(x)` of all `n` agents, Eq. (10), with weights `w`. -/
noncomputable def compositeScore {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (w : ℕ → ℝ) (S : ℕ → E) : E :=
  compositeScoreAux n w S n

/-- The paper's composite score `s_t^{(1:n)}(x)` for the bids `b_1 ≥ … ≥ b_n`: the recursion
(10)–(11) with the normalized weights `w^{(i)}` of p. 25. -/
noncomputable def bidCompositeScore {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (b : ℕ → ℝ) (S : ℕ → E) : E :=
  compositeScore n (normalizedWeight n b) S

end DiffusionBanner


