-- Prove2me | Definitions.hex_59.hex_6f.Def_PropRankAgg_UJR
-- name    : PropRankAgg_UJR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:18.912638+00:00
-- url     : https://prove2.me/theorems/596f1554-607d-523f-8cc5-275418a66cfd
-- title:
--   uJR (Definition 2.2), threshold multiplied out
-- statement:
--   A ranking $\rhd$ satisfies **unanimous justified representation** for $R$ if $u(\succ, \rhd) \ge 1$ for every $\succ$ with $R(\succ) \ge 1/\binom m2$.
--
--   **Formalization Note** The threshold is written $R(\succ) \binom m2 \ge 1$: the printed condition for $m \ge 2$; for $m \le 1$ the printed $1/\binom m2 = 1/0$ is undefined and uJR imposes nothing.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Definition 2.2, p. 5 (PDF 6)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- **Unanimous justified representation** (Definition 2.2, arXiv:2508.16177v2, p. 5, PDF 6): the
ranking `▷` satisfies uJR for `R` if `u(≻, ▷) ≥ 1` for every `≻ ∈ ℛ` with `R(≻) ≥ 1/C(m,2)`.

**Formalization Note** The threshold is written multiplied out, `R(≻) · C(m,2) ≥ 1`. For `m ≥ 2`
(`C(m,2) > 0`) this is the printed condition; for `m ≤ 1` the printed `1/C(m,2) = 1/0` is undefined,
and the multiplied form makes uJR impose nothing (no ranking can then gain any utility). -/
def UJR {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : Prop :=
  ∀ p, 1 ≤ R p * (m.choose 2 : ℝ) → 1 ≤ util p o

end PropRankAgg


