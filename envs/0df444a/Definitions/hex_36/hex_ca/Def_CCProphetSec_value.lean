-- Prove2me | Definitions.hex_36.hex_ca.Def_CCProphetSec_value
-- name    : CCProphetSec_value
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:10.435798+00:00
-- url     : https://prove2.me/theorems/36ca685c-5d0d-5d1e-94f8-d3f4bd0b4eac
-- title:
--   Expected value E[ALG] on k copies
-- statement:
--   $\mathbb E[\mathrm{ALG}]=\int \mathrm{ALG}(x)\,d(\text{inputLaw } n\,k\,F)(x)\in[0,\infty]$, a lower Lebesgue integral, so infinite-mean instances need no extra hypothesis.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Definition 2.1, pp. 6–7

import Mathlib
import Definitions.hex_25.hex_6d.Def_CCProphetSec_inputLaw
import Definitions.hex_77.hex_12.Def_CCProphetSec_reward

open MeasureTheory
open scoped NNReal ENNReal

namespace CCProphetSec

/-- **The expected value `E[ALG(V⃗, t⃗)]` of a rule on `k` copies of an instance.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Definition 2.1, pp. 6–7 (PDF 6–7): "`E[ALG(V⃗, t⃗)] ≥ (1 − ε) · E[OPT]`"; the expectation is over
the values, the arrival times and the algorithm's randomness (p. 6).

**Formalization Note.** A lower Lebesgue integral in `[0, ∞]` of `reward D` under `inputLaw n k F`:
values are non-negative and the paper puts no integrability condition on `Δ`, so an infinite
expectation is allowed and needs no extra hypothesis. -/
noncomputable def value (n k : ℕ) (F : Fin n → Measure ℝ≥0) (D : Rule n k) : ℝ≥0∞ :=
  ∫⁻ x, (reward D x : ℝ≥0∞) ∂(inputLaw n k F)

end CCProphetSec


