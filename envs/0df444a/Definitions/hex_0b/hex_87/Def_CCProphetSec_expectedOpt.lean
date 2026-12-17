-- Prove2me | Definitions.hex_0b.hex_87.Def_CCProphetSec_expectedOpt
-- name    : CCProphetSec_expectedOpt
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:58:56.82501+00:00
-- url     : https://prove2.me/theorems/0b878368-91a5-5e15-9adf-9c33390879ea
-- title:
--   The prophet benchmark E[OPT] of the original instance
-- statement:
--   $\mathbb E[\mathrm{OPT}]=\mathbb E[\max_{i\in[n]}V_i]$ for independent $V_i\sim F_i$ (no copies), in $[0,\infty]$; the maximum over $n=0$ rewards is $0$.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 6

import Mathlib

open MeasureTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- **The prophet's benchmark `E[OPT]`, `OPT = max_{i ∈ [n]} V_i` of the original instance.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 6 (PDF 6): "We denote by OPT the distribution of the maximum value of the
original instance (without the additional copies), i.e., `OPT = max_{i∈[n]} V_i`."

**Formalization Note.** `V_1, …, V_n` are independent with laws `F i` (product measure); there are
no copies. The maximum is `Finset.univ.sup` in `ℝ≥0` (`0` for `n = 0`), and the expectation is a
lower Lebesgue integral in `[0, ∞]`, so infinite-mean instances need no extra hypothesis. -/
noncomputable def expectedOpt {n : ℕ} (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ v, ((Finset.univ.sup v : ℝ≥0) : ℝ≥0∞) ∂(Measure.pi F)

end CCProphetSec


