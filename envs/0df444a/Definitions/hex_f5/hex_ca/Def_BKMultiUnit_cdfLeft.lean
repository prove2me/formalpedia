-- Prove2me | Definitions.hex_f5.hex_ca.Def_BKMultiUnit_cdfLeft
-- name    : BKMultiUnit_cdfLeft
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:00.997472+00:00
-- url     : https://prove2.me/theorems/f5ca3685-66b5-554b-8b45-00c9f6103f17
-- title:
--   The CDF convention $F(v)=\Pr_{x\sim F}[x<v]$
-- statement:
--   The paper's CDF convention (Section 2): $F(v)=\Pr_{x\sim F}[x<v]$, with a strict inequality, so that $1-F(p)=\Pr[x\ge p]$ is the closed upper tail and $p\,(1-F(p))$ is the revenue of posting price $p$ to one buyer. In Lean, `cdfLeft μ v` is the real number $\mu((-\infty,v))$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 2 (Model), p. 8

import Mathlib

open MeasureTheory

namespace BKMultiUnit

/-- The paper's **CDF convention** (Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 2 "Model", p. 8 (PDF p. 8)):
`F(v) = Pr_{x∼F}[x < v]` (strict inequality, so `F` is left-continuous and
`1 − F(p) = Pr[x ≥ p]` is the closed upper tail).

Formalization Note. `cdfLeft μ v = μ((−∞, v)).toReal`; for a probability measure the value is the
real number `Pr[x < v] ∈ [0, 1]` (no `⊤` arises). -/
noncomputable def cdfLeft (μ : Measure ℝ) (v : ℝ) : ℝ :=
  (μ (Set.Iio v)).toReal

end BKMultiUnit


