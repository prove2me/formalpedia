-- Prove2me | Definitions.hex_66.hex_99.Def_CCProphetSec_blindTie
-- name    : CCProphetSec_blindTie
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:22:24.557516+00:00
-- url     : https://prove2.me/theorems/669917c5-2f5e-502f-8728-e2e0693291f2
-- title:
--   Blind tie-breaking level for a quantile a
-- statement:
--   With $x^*=\mathrm{blindTau}(F,a)$, $\mathrm{blindTie}(F,a)=\max\{u\in[0,1] : \Pr[\mathrm{OPT}\le_{\mathrm{lex}}(x^*,u)]\le a\}$, so $(x^*,\mathrm{blindTie})$ is the lexicographic $\max\{(x,u)\mid\Pr[\mathrm{OPT}\le(x,u)]\le a\}$ and $\Pr[\mathrm{OPT}\le(x^*,u^*)]=a$ for $a\in[0,1)$ (p. 8: $\Pr[\mathrm{OPT}\le\tau(t)]=\alpha(t)$).
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2, pp. 7–8

import Mathlib
import Definitions.hex_7b.hex_3f.Def_CCProphetSec_blindTau

open scoped NNReal

namespace CCProphetSec

/-- **The tie-breaking part of the blind threshold for quantile `a`.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2, pp. 7–8 (PDF 7–8): "`τ(t) = max{x | Pr[OPT ≤ x] ≤ α(t)}`" and, with ties broken by
randomization, "`Pr[OPT ≤ τ(t)] = α(t)`".

With `x* = blindTau F a`, `blindTie F a = max{u ∈ [0, 1] | Pr[OPT ≤ (x*, u)] ≤ a}`, so that
`(x*, blindTie F a)` is the lexicographic `max{(x, u) | Pr[OPT ≤ (x, u)] ≤ a}` on the tie-broken
instance, and `Pr[OPT ≤ (x*, blindTie F a)] = a` for `a ∈ [0, 1)`.

**Formalization Note.** Written as `sSup` over `u ∈ [0, 1]`. For `a ∈ [0, 1)` the set contains `0`
(`Pr[OPT < x*] ≤ a`) and is closed (continuity in `u`), so the supremum is a maximum. When no
reward has an atom at `x*` the probability does not depend on `u` and the value is `1`: the rule
then accepts exactly `V > x*`, the paper's rule. -/
noncomputable def blindTie {n : ℕ} (F : Fin n → MeasureTheory.Measure ℝ≥0) (a : ℝ) : ℝ :=
  sSup {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ lexCdf F (blindTau F a) u ≤ a}

end CCProphetSec


