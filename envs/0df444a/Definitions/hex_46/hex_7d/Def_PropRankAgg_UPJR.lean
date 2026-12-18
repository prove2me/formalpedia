-- Prove2me | Definitions.hex_46.hex_7d.Def_PropRankAgg_UPJR
-- name    : PropRankAgg_UPJR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:48.40506+00:00
-- url     : https://prove2.me/theorems/467d29a5-d77a-51f0-b46f-2bdd525031d8
-- title:
--   uPJR (Definition 2.1)
-- statement:
--   A ranking $\rhd$ satisfies **unanimous proportional justified representation** for a profile $R$ if $u(\succ, \rhd) \ge \lfloor R(\succ) \binom m2 \rfloor$ for all $\succ \in \mathcal R$.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, Definition 2.1, p. 5 (PDF 6)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- **Unanimous proportional justified representation** (Definition 2.1, arXiv:2508.16177v2, p. 5,
PDF 6): the ranking `▷` satisfies uPJR for the profile `R` if `u(≻, ▷) ≥ ⌊R(≻) · C(m,2)⌋` for all
`≻ ∈ ℛ`. -/
def UPJR {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : Prop :=
  ∀ p, ⌊R p * (m.choose 2 : ℝ)⌋ ≤ (util p o : ℤ)

end PropRankAgg


