-- Prove2me | Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
-- name    : BKMultiUnit_truncExp
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:05.311481+00:00
-- url     : https://prove2.me/theorems/f5c98225-cccf-5ee1-a424-64f6aaf92576
-- title:
--   The $r$-truncated exponential distribution $F_{(0,r)}$ (Definition 3.1)
-- statement:
--   **Definition 3.1.** For $r\in[1,e]$, $F_{(0,r)}$ has support $[0,r]$ and $F_{(0,r)}(v)=1-r^{-v/r}$ for $v\in[0,r]$, $F_{(0,r)}(v)=1$ for $v>r$.
--
--   With the convention $F(v)=\Pr[x<v]$, this is the law with density $\frac{\ln r}{r}e^{-(\ln r/r)v}$ on $[0,r)$ plus an atom of mass $1/r$ at $r$; its tail $\Pr[x\ge v]$ is $r^{-v/r}$ on $[0,r]$. $r=1$ is the point mass at $1$. The measure is defined for every real $r$ (a probability measure for $r\ge1$); Appendix E.1 also uses it as the $\frac1{q^*}$-truncated distribution.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 3.1, p. 12

import Mathlib

open MeasureTheory

namespace BKMultiUnit

/-- The **`r`-truncated exponential distribution** `F_(0,r)` (Babaioff, Feng and Luo, arXiv:2602.11959v1,
Definition 3.1, p. 12 (PDF p. 12)): support `[0, r]` and
`F_(0,r)(v) = 1 − r^{−v/r}` for `v ∈ [0, r]`, `F_(0,r)(v) = 1` for `v ∈ (r, ∞)`.

Formalization Note. With the paper's convention `F(v) = Pr[x < v]`, the closed tail is
`Pr[x ≥ v] = r^{−v/r}` on `[0, r]` and `0` above `r`, i.e. the law has an atom of mass
`r^{−1} = 1/r` at `r`. It is written as that law: the density
`(log r / r) · exp(−(log r / r) · v)` (the derivative of `1 − r^{−v/r}`) on `[0, r)` plus the
atom `(1/r) · δ_r`; on `[0, r]` its closed tail is `r^{−v/r}`. `r = 1` gives the point mass at `1`.
Defined for every real `r`; it is a probability measure for `r ≥ 1`, and the paper uses
`r ∈ [1, e]` (`texpClass`); Appendix E.1 also writes it as the `1/q*`-truncated distribution. -/
noncomputable def truncExp (r : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ico 0 r)).withDensity
      (fun v => ENNReal.ofReal (Real.log r / r * Real.exp (-(Real.log r / r) * v)))
    + ENNReal.ofReal (1 / r) • Measure.dirac r

end BKMultiUnit


