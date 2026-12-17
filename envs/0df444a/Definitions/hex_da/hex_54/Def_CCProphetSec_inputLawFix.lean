-- Prove2me | Definitions.hex_da.hex_54.Def_CCProphetSec_inputLawFix
-- name    : CCProphetSec_inputLawFix
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:16:12.13529+00:00
-- url     : https://prove2.me/theorems/da545961-17a1-5c68-a9ee-31d03c192c0e
-- title:
--   The input law conditioned on t_e = t
-- statement:
--   The input law with reward $e$'s arrival time fixed to $t$ (point mass) and every other coordinate as in `inputLaw`: the regular conditional law given $t_e=t$.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Observation 2.1, p. 9

import Mathlib
import Definitions.hex_81.hex_4a.Def_CCProphetSec_unif01

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **The input law conditioned on `t_e = t`.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Observation 2.1, p. 9 (PDF 9): "`Pr[T ≥ t_i | t_i = t] ≥ Pr[T ≥ t]`".

The law of the input when reward `e`'s arrival time is fixed to `t` and every other coordinate is
as in `inputLaw` (independent uniform times, values `V_{e'} ~ F e'.1`, uniform marks).

**Formalization Note.** Conditioning on the null event `t_e = t` is encoded by this regular
conditional law (the product structure makes it the canonical version for every `t`). -/
noncomputable def inputLawFix (n k : ℕ) (F : Fin n → Measure ℝ≥0) (e : Fin n × Fin k) (t : ℝ) :
    Measure (Fin n × Fin k → ℝ × ℝ≥0 × ℝ) :=
  Measure.pi fun e' : Fin n × Fin k =>
    (if e' = e then Measure.dirac t else unif01).prod ((F e'.1).prod unif01)

end CCProphetSec


