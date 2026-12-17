-- Prove2me | Definitions.hex_bc.hex_f5.Def_CCProphetSec_maxLaw
-- name    : CCProphetSec_maxLaw
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:59:16.51547+00:00
-- url     : https://prove2.me/theorems/bcf520a3-23e0-58ff-b173-63cc918bf3e7
-- title:
--   The law F₁ · … · Fₘ of the maximum of independent samples
-- statement:
--   $F_1\cdots F_m$ is the law of $\max_i V_i$ for independent $V_i\sim F_i$ (image of the product law under the maximum); its CDF is the product of the CDFs.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 8

import Mathlib

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **The law `F_1 · … · F_m` of the maximum of independent samples.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 8 (PDF 8): "For two distributions `D_1, D_2`, we denote by `D_1 · D_2`, the
distribution of the maximum between two independent samples from `D_1`, and `D_2` (which has a CDF
of the product of the CDF's of `D_1`, and `D_2`)."

`maxLaw F` is the image of the product law `⊗_i F i` under `v ↦ max_i v_i`; `D_1 · D_2` is
`maxLaw ![D_1, D_2]` and `F_1 · … · F_n` is `maxLaw F`.

**Formalization Note.** The maximum is `Finset.univ.sup` in `ℝ≥0`. -/
noncomputable def maxLaw {m : ℕ} (F : Fin m → Measure ℝ≥0) : Measure ℝ≥0 :=
  (Measure.pi F).map fun v => Finset.univ.sup v

end CCProphetSec


