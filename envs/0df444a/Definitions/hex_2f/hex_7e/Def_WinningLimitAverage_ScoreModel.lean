-- Prove2me | Definitions.hex_2f.hex_7e.Def_WinningLimitAverage_ScoreModel
-- name    : WinningLimitAverage_ScoreModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:28.576683+00:00
-- url     : https://prove2.me/theorems/2f7e813b-63df-51cc-bb91-4acf3478017c
-- title:
--   Score model of IC: $\mathbf S\sim\mathrm{Unif}[0,1]^{n\times m}$, and the voter groups $V_1,\dots,V_k$
-- statement:
--   **Score model.** Every voter–candidate pair gets an independent score $s_{v,a}\sim\mathrm{Unif}[0,1]$; voter $v$ ranks the candidates by decreasing score ($a\succ_{R_v}b\iff s_{v,a}>s_{v,b}$; ties have probability $0$). The score matrix is $\mathbf S=(s_{v,a})_{v\in[n],a\in[m]}$.
--
--   **Voter groups** (proofs of Theorems 3.1 and 4.1, Definition 4.2): $V_i=\{\lceil\tfrac{i-1}{k}n\rceil+1,\dots,\lceil\tfrac ik n\rceil\}$ for $i\in[k]$.
--
--   **Formalization Note** $\mathrm{Unif}[0,1]$ is Lebesgue measure restricted to $[0,1]$ and the law of $\mathbf S$ is the product measure. Groups and voters are 0-based: group `i : Fin k` is the paper's $V_{i+1}$ and contains the 0-based voters $v$ with $\lceil in/k\rceil\le v<\lceil(i+1)n/k\rceil$.
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, §2, printed p. 7, PDF 8; printed pp. 13 and 19, PDF 14 and 20

import Mathlib

namespace WinningLimitAverage

open MeasureTheory

/-- The uniform distribution `Unif[0, 1]` on `ℝ`: Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def unifIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- A score matrix `S = (s_{v,a})_{v ∈ [n], a ∈ [m]}`: `s v a` is voter `v`'s score of candidate `a`
(printed p. 7, PDF 8). -/
abbrev ScoreMatrix (n m : ℕ) : Type := Fin n → Fin m → ℝ

/-- The law of the score matrix in the **score model** of `IC(n, m)` (printed p. 7, PDF 8): the
`n m` scores `s_{v,a}` are independent and `Unif[0, 1]`, i.e. `S ∼ Unif[0,1]^{n×m}`. Voter `v`
ranks the candidates by decreasing score (`a ≻_{R_v} b ⟺ s_{v,a} > s_{v,b}`); ties have
probability `0`. -/
noncomputable def scoreMeasure (n m : ℕ) : Measure (ScoreMatrix n m) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => unifIcc

/-- `Pr_{S ∼ Unif[0,1]^{n×m}}[E]`. -/
noncomputable def scoreProb (n m : ℕ) (E : Set (ScoreMatrix n m)) : ℝ :=
  (scoreMeasure n m E).toReal

/-- The voter groups `V_1, …, V_k` used in the proofs of Theorems 3.1 and 4.1 (printed pp. 13 and
19, PDF 14 and 20): `V_i = {⌈(i−1) n / k⌉ + 1, …, ⌈i n / k⌉}`.

**Formalization Note** Groups and voters are 0-indexed: `voterGroup n k i` with `i : Fin k` is the
paper's `V_{i+1}`, and voter `v : Fin n` is the paper's voter `v + 1`, so
`v + 1 ∈ V_{i+1} ⟺ ⌈i n / k⌉ ≤ v < ⌈(i+1) n / k⌉`. -/
noncomputable def voterGroup (n k : ℕ) (i : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun v =>
    ⌈(i : ℝ) * n / k⌉₊ ≤ (v : ℕ) ∧ (v : ℕ) < ⌈((i : ℝ) + 1) * n / k⌉₊

end WinningLimitAverage


