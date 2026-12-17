-- Prove2me | Definitions.hex_04.hex_87.Def_BKMultiUnit_truncGP
-- name    : BKMultiUnit_truncGP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:12.269087+00:00
-- url     : https://prove2.me/theorems/048723ea-522e-5da8-bb3c-b29e6f9b1d22
-- title:
--   The $r$-truncated $\lambda$-generalized Pareto distribution $F_{(\lambda,r)}$ (Definition 4.1)
-- statement:
--   **Definition 4.1.** For $\lambda\in(0,1]$ and $r\in[1,(1-\lambda)^{-1/\lambda}]$, $F_{(\lambda,r)}$ has support $[0,r]$ and $F_{(\lambda,r)}(v)=1-\bigl(\frac{r^\lambda-1}{r}v+1\bigr)^{-1/\lambda}$ on $[0,r]$, $1$ for $v>r$.
--
--   With $F(v)=\Pr[x<v]$ and $c=(r^\lambda-1)/r$, this is the law with density $\frac c\lambda(cv+1)^{-1/\lambda-1}$ on $[0,r)$ plus an atom of mass $1/r$ at $r$ (footnote 7: the mass $1/r$ above $r$ collapsed onto $r$). The measure is defined for all real $\lambda,r$ and is used for $\lambda\in(0,1]$, $r\ge1$. The $\lambda=0$ member of the family is $F_{(0,r)}$ (footnote 8).
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 4.1, p. 15

import Mathlib

open MeasureTheory

namespace BKMultiUnit

/-- The **`r`-truncated `λ`-generalized Pareto distribution** `F_(λ,r)` (Babaioff, Feng and Luo,
arXiv:2602.11959v1, Definition 4.1, p. 15 (PDF p. 15)), for `λ ∈ (0, 1]` and
`r ∈ [1, (1 − λ)^{−1/λ}]`: support `[0, r]` and
`F_(λ,r)(v) = 1 − ((r^λ − 1)/r · v + 1)^{−1/λ}` for `v ∈ [0, r]`, `1` for `v ∈ (r, ∞)`.

Formalization Note. With `F(v) = Pr[x < v]` the closed tail on `[0, r]` is
`((r^λ − 1)/r · v + 1)^{−1/λ}`, which equals `1/r` at `v = r`: the law is the density
`(c/λ) · (c v + 1)^{−1/λ − 1}`, `c = (r^λ − 1)/r` (the derivative of the CDF), on `[0, r)` plus an
atom `(1/r) · δ_r` (footnote 7: the mass `1/r` above `r` collapsed onto `r`). Defined for all
real `λ, r`; used for `λ ∈ (0, 1]`, `r ≥ 1` (`worstClass`). The `λ = 0` member of the family is
`truncExp` (footnote 8). -/
noncomputable def truncGP (lam r : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ico 0 r)).withDensity
      (fun v => ENNReal.ofReal ((r ^ lam - 1) / r / lam *
        ((r ^ lam - 1) / r * v + 1) ^ (-1 / lam - 1)))
    + ENNReal.ofReal (1 / r) • Measure.dirac r

end BKMultiUnit


