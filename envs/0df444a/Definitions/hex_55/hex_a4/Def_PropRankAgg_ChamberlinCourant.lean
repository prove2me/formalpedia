-- Prove2me | Definitions.hex_55.hex_a4.Def_PropRankAgg_ChamberlinCourant
-- name    : PropRankAgg_ChamberlinCourant
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:41.286862+00:00
-- url     : https://prove2.me/theorems/55a46d5b-dbe2-57eb-a849-d160f31af2a7
-- title:
--   Chamberlin–Courant SWF (every maximizer)
-- statement:
--   With $s(0) = 0$ and $s(x) = 1$ for $x > 0$, the Chamberlin–Courant SWF chooses a ranking $\rhd$ maximizing $\sum_{\succ} R(\succ)\, s(u(\succ, \rhd))$, ties broken arbitrarily.
--
--   **Formalization Note** Encoded as the relation "$\rhd$ is a maximizer".
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, §3, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- The **Chamberlin–Courant score** of `▷` for `R` (arXiv:2508.16177v2, §3, p. 7, PDF 8):
`∑_{≻ ∈ ℛ} R(≻) · s(u(≻, ▷))` with `s(0) = 0` and `s(x) = 1` for `x > 0`. -/
def ccScore {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : ℝ :=
  ∑ p, R p * (if 0 < util p o then (1 : ℝ) else 0)

/-- `▷` is a ranking the **Chamberlin–Courant SWF** may choose for `R` (arXiv:2508.16177v2, §3,
p. 7): `▷` maximizes `∑_{≻} R(≻) · s(u(≻, ▷))`, "with ties broken arbitrarily".

**Formalization Note** Encoded as the relation "`▷` is a maximizer", so a statement about the
Chamberlin–Courant SWF holds for every tie-breaking. A maximizer exists since `ℛ` is finite. -/
def IsCCOutput {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : Prop :=
  ∀ o' : Ranking m, ccScore R o' ≤ ccScore R o

end PropRankAgg


