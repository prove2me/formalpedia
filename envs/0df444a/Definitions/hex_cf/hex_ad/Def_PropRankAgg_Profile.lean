-- Prove2me | Definitions.hex_cf.hex_ad.Def_PropRankAgg_Profile
-- name    : PropRankAgg_Profile
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:23.152872+00:00
-- url     : https://prove2.me/theorems/cfadbd65-ccb3-58bf-b667-c628fab62f2f
-- title:
--   Profiles $R : \mathcal R \to [0,1]$, subprofiles $S \le R$ and the size $|S|$
-- statement:
--   A **profile** is a function $R : \mathcal R \to [0,1]$ with $\sum_{\succ \in \mathcal R} R(\succ) = 1$ (real weights on all $m!$ rankings). A **subprofile** of $R$ is $S : \mathcal R \to [0,1]$ with $S(\succ) \le R(\succ)$ for all $\succ$; its size is $|S| = \sum_{\succ} S(\succ)$.
--
--   **Formalization Note** The bound $S \le 1$ is implied by $S \le R \le 1$ and is not written separately.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, §2, p. 4 (PDF 5)

import Mathlib
import Definitions.hex_e0.hex_d5.Def_PropRankAgg_laterCands

open ManipPotential

namespace PropRankAgg

/-- A **(ranking) profile** (arXiv:2508.16177v2, §2, p. 4, PDF 5): a function `R : ℛ → [0, 1]` with
`∑_{≻ ∈ ℛ} R(≻) = 1`. The weights are arbitrary nonnegative reals (not voter counts), one for every
one of the `m!` rankings. -/
def IsProfile {m : ℕ} (R : Ranking m → ℝ) : Prop :=
  (∀ p, 0 ≤ R p ∧ R p ≤ 1) ∧ ∑ p, R p = 1

/-- `S` is a **subprofile** of `R` (arXiv:2508.16177v2, §2, p. 4): `S : ℛ → [0, 1]` with
`S(≻) ≤ R(≻)` for all `≻ ∈ ℛ`.

**Formalization Note** The bound `S(≻) ≤ 1` is not written separately: it follows from `S ≤ R`
whenever `R` is a profile, which is the only way subprofiles are used. -/
def IsSubprofile {m : ℕ} (R S : Ranking m → ℝ) : Prop :=
  ∀ p, 0 ≤ S p ∧ S p ≤ R p

/-- The **size** `|S| = ∑_{≻ ∈ ℛ} S(≻)` of a subprofile (arXiv:2508.16177v2, §2, p. 4). -/
def size {m : ℕ} (S : Ranking m → ℝ) : ℝ :=
  ∑ p, S p

end PropRankAgg


