-- Prove2me | Definitions.hex_81.hex_4a.Def_CCProphetSec_unif01
-- name    : CCProphetSec_unif01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:58:46.769696+00:00
-- url     : https://prove2.me/theorems/814aa78c-3d8e-5cd6-8e45-7caf479c042a
-- title:
--   Uniform law on [0, 1] (arrival times and marks)
-- statement:
--   The uniform law $\mathrm{Unif}[0,1]$ on $\mathbb R$ (Lebesgue measure restricted to $[0,1]$). Every arrival time $t_{i,j}$ and every tie-breaking mark $U_{i,j}$ has this law.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, Continuous-Time Model, p. 6

import Mathlib

open MeasureTheory

namespace CCProphetSec

/-- **The uniform law on `[0, 1]`** (arrival times and tie-breaking marks).

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, "Continuous-Time Model", p. 6 (PDF 6): "each random variable `V_i` is
associated with an arrival time `t_i`, where the `t_i`'s are independent, and are distributed
uniformly over the interval `[0, 1]`."

**Formalization Note.** Lebesgue measure restricted to `[0, 1]`, a probability measure on `ℝ`.
It is the law of every arrival time and of every tie-breaking mark (see `inputLaw`). -/
noncomputable def unif01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

end CCProphetSec


