-- Prove2me | Definitions.hex_74.hex_df.Def_WinningLimitAverage_DiscretizationEvents
-- name    : WinningLimitAverage_DiscretizationEvents
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:22.668806+00:00
-- url     : https://prove2.me/theorems/74df59ff-f6cf-5a55-af67-01dbba11d913
-- title:
--   The events $A_{\mathrm D}$ (Lemma 4.5) and $A_{\mathrm R}$ (Lemma 4.7)
-- statement:
--   For a score matrix $\mathbf S$:
--
--   - $A_{\mathrm D}$: for each candidate $a\in[m]$ there is $\beta\in\mathrm{DS}$ with $B(\beta)>(\frac{2\ln m}{m})^{\frac{n^4-1}{n^4}}$ and $|\{v\in[n]: s_{v,a}<\beta_v\}|=n$.
--   - $A_{\mathrm R}$: for every $\beta\in\mathrm{DS}$ with $B(\beta)>\frac{2\ln m}{m}$ there is a candidate $a\in[m]$ with $|\{v\in[n]: s_{v,a}>\beta_v\}|\ge n-1$.
--
--   **Formalization Note** $n-1$ is computed in $\mathbb R$.
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Lemmas 4.5 and 4.7, printed pp. 25–26, PDF 26–27

import Mathlib
import Definitions.hex_2f.hex_7e.Def_WinningLimitAverage_ScoreModel
import Definitions.hex_97.hex_5b.Def_WinningLimitAverage_DiscreteScores

namespace WinningLimitAverage

/-- The event `A_D` of Lemma 4.5 (printed p. 25, PDF 26): for each candidate `a ∈ [m]` there is
`β ∈ DS` with `B(β) > (2 ln m / m)^{(n⁴−1)/n⁴}` and `|{v ∈ [n] : s_{v,a} < β_v}| = n`. -/
def eventAD (n m : ℕ) : Set (ScoreMatrix n m) :=
  {s | ∀ a : Fin m, ∃ β ∈ DS n m,
    dsBase m ^ (((n : ℝ) ^ 4 - 1) / (n : ℝ) ^ 4) < scoreSummary n β ∧
      (Finset.univ.filter fun v => s v a < β v).card = n}

/-- The event `A_R` of Lemma 4.7 (printed p. 26, PDF 27): for every `β ∈ DS` with
`B(β) > 2 ln m/m` there is a candidate `a ∈ [m]` with `|{v ∈ [n] : s_{v,a} > β_v}| ≥ n − 1`.

**Formalization Note** `n − 1` is computed in `ℝ`. -/
def eventAR (n m : ℕ) : Set (ScoreMatrix n m) :=
  {s | ∀ β ∈ DS n m, dsBase m < scoreSummary n β →
    ∃ a : Fin m, (n : ℝ) - 1 ≤ ((Finset.univ.filter fun v => β v < s v a).card : ℝ)}

end WinningLimitAverage


