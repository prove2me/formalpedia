-- Prove2me | Definitions.hex_7b.hex_3f.Def_CCProphetSec_blindTau
-- name    : CCProphetSec_blindTau
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:49.447133+00:00
-- url     : https://prove2.me/theorems/7b3f50c6-a2e0-52d6-ac3f-6dc43e6f2780
-- title:
--   Blind threshold value for a quantile a
-- statement:
--   $\mathrm{blindTau}(F,a)=\inf\{x\ge0 : \Pr[\mathrm{OPT}\le x]>a\}$. When $\Pr[\mathrm{OPT}\le\cdot]$ is continuous this is the paper's $\tau=\max\{x\mid \Pr[\mathrm{OPT}\le x]\le a\}$; in general it is the value coordinate of the lexicographic threshold on the tie-broken instance.
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, p. 7

import Mathlib
import Definitions.hex_2f.hex_e6.Def_CCProphetSec_lexCdf

open scoped NNReal

namespace CCProphetSec

/-- **The value part of the blind threshold for quantile `a`.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, p. 7 (PDF 7): "`τ(t) = max{x | Pr[OPT ≤ x] ≤ α(t)}`".

`blindTau F a = inf {x ≥ 0 | Pr[OPT ≤ x] > a}`. When `Pr[OPT ≤ ·]` is continuous this is the
paper's `max{x | Pr[OPT ≤ x] ≤ a}`; in general it is the value coordinate of the lexicographic
threshold `max{(x, u) | Pr[OPT ≤ (x, u)] ≤ a}` of the tie-broken instance (see `blindTie`).

**Formalization Note.** For `a ∈ [0, 1)` (the paper's range of `α`) the set is nonempty, since
`Pr[OPT ≤ x] → 1`; `IsBlind` requires `α(t) ∈ [0, 1)`. -/
noncomputable def blindTau {n : ℕ} (F : Fin n → MeasureTheory.Measure ℝ≥0) (a : ℝ) : ℝ≥0 :=
  sInf {x : ℝ≥0 | a < lexCdf F x 1}

end CCProphetSec


