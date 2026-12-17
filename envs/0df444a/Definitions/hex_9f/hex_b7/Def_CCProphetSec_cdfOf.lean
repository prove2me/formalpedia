-- Prove2me | Definitions.hex_9f.hex_b7.Def_CCProphetSec_cdfOf
-- name    : CCProphetSec_cdfOf
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:59:09.181618+00:00
-- url     : https://prove2.me/theorems/9fb71f8e-740f-5fa0-ae25-173e2dc76ee7
-- title:
--   The CDF of a distribution on [0, ∞)
-- statement:
--   $F(x)=F([0,x])$ for a distribution $F$ on $[0,\infty)$; the paper uses $F_i$ for both the distribution and its CDF.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 8

import Mathlib

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **The CDF of a distribution on the non-negative reals.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 8 (PDF 8): "We abuse notation and use `F_i` to denote both the distribution and
its CDF."

`cdfOf F x = F([0, x])`, as a real number. -/
noncomputable def cdfOf (F : Measure ℝ≥0) (x : ℝ≥0) : ℝ := (F (Set.Iic x)).toReal

end CCProphetSec


