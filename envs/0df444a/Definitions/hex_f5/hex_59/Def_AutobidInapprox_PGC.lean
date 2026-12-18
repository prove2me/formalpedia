-- Prove2me | Definitions.hex_f5.hex_59.Def_AutobidInapprox_PGC
-- name    : AutobidInapprox_PGC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:45.920104+00:00
-- url     : https://prove2.me/theorems/f55916d1-9ef6-5718-93a5-a90408d22592
-- title:
--   The projection games conjecture (Conjecture 3.5)
-- statement:
--   There is $c>0$ (and constants $C$, $d$ and a function $g\to0$) such that for every $a\in(0,c]$ there is a polynomial-time map $f$ from CNF formulas (`CookPvsNP.SAT`, input length $|w|$, $n=|w|+1$) to regular label cover instances with size $\le C\,n^{1+g(|w|)}n^{ad}$ and alphabet $\le C\,n^{ad}$, i.e. $n^{1+o(1)}\mathrm{poly}(1/\delta)$ and $\mathrm{poly}(1/\delta)$ for $\delta=n^{-a}\ge n^{-c}$; satisfiable formulas map to instances with a labeling satisfying every edge, unsatisfiable ones to instances in which every labeling satisfies at most a $\delta=n^{-a}$ fraction of the edges. Only the polynomially small soundness values $\delta=n^{-a}$ are required, and the lower bound on $\delta$ is in terms of the input size $n$ (as in Moshkovitz 2015).
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Conjecture 3.5, p. 11 (PDF 13)

import Mathlib
import Definitions.hex_f4.hex_29.Def_AutobidInapprox_LabelCover

noncomputable section
open Classical Filter Topology

namespace AutobidInapprox

/-- **The projection games conjecture** (Conjecture 3.5, arXiv:2602.09110v1, p. 11; Moshkovitz
2015). There is a constant `c > 0` such that for soundness `δ = n^{-a}` with `0 < a ≤ c` (so
`δ ≥ n^{-c}`), SAT on inputs of size `n` reduces in polynomial time to regular label cover
instances of size `n^{1+o(1)}·poly(1/δ)` over an alphabet of size `poly(1/δ)`: satisfiable formulas
go to instances with a labeling satisfying every edge, unsatisfiable ones to instances in which every
labeling satisfies at most a `δ` fraction of the edges.

Conventions: SAT is the published `CookPvsNP.SAT` (CNF formulas over a four-letter alphabet); `n` is
written `|w| + 1` so that `n ≥ 1`; `poly(1/δ)` is `C·(1/δ)^d` and `o(1)` is a function `g → 0`, with
`C, d, g` not depending on `a`. Only the polynomially small soundness values `δ = n^{-a}` are
required. -/
def ProjectionGamesConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ d : ℕ, ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧
    ∀ a : ℝ, 0 < a → a ≤ c →
      ∃ f : List CookPvsNP.SatSym → LabelCover,
        CookPvsNP.PolyTimeComputable (fun w => (f w).enc) ∧
        ∀ w : List CookPvsNP.SatSym,
          (f w).Regular ∧
          ((f w).size : ℝ) ≤ C * ((w.length : ℝ) + 1) ^ (1 + g w.length) * ((w.length : ℝ) + 1) ^ (a * d) ∧
          ((f w).s : ℝ) ≤ C * ((w.length : ℝ) + 1) ^ (a * d) ∧
          (w ∈ CookPvsNP.SAT → (f w).AllSat) ∧
          (w ∉ CookPvsNP.SAT → (f w).AtMostSat (((w.length : ℝ) + 1) ^ (-a)))

end AutobidInapprox


