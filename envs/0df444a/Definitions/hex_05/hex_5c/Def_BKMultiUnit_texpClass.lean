-- Prove2me | Definitions.hex_05.hex_5c.Def_BKMultiUnit_texpClass
-- name    : BKMultiUnit_texpClass
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:42.921653+00:00
-- url     : https://prove2.me/theorems/055c65fa-cca8-5411-a0a9-d6027393083e
-- title:
--   The class $\mathcal F_{TEXP}=\{F_{(0,r)}: r\in[1,e]\}$
-- statement:
--   **Definition 3.1 (class).** $\mathcal F_{TEXP}\triangleq\{F_{(0,r)} : r\in[1,e]\}$, the truncated exponential distributions.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 3.1, p. 12

import Mathlib
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp

open MeasureTheory

namespace BKMultiUnit

/-- The class of **truncated exponential distributions**
`F_TEXP ≜ {F_(0,r) : r ∈ [1, e]}` (Babaioff, Feng and Luo, arXiv:2602.11959v1, Definition 3.1,
p. 12 (PDF p. 12)). -/
def texpClass : Set (Measure ℝ) :=
  {μ | ∃ r ∈ Set.Icc (1 : ℝ) (Real.exp 1), μ = truncExp r}

end BKMultiUnit


