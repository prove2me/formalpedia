-- Prove2me | Definitions.hex_69.hex_67.Def_PropRankAgg_SquaredKemeny
-- name    : PropRankAgg_SquaredKemeny
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:52.781334+00:00
-- url     : https://prove2.me/theorems/696774d4-d7e6-55d0-b5c4-99df8398454e
-- title:
--   Squared Kemeny cost and the Squared Kemeny rule (every minimizer)
-- statement:
--   The Squared Kemeny rule chooses $\mathrm{SqK}(R) \in \arg\min_{\rhd} \sum_{\succ} R(\succ)\, \mathrm{swap}(\succ, \rhd)^2$.
--
--   **Formalization Note** The tie-breaking is unspecified in the paper; the rule is the relation "$\rhd$ is a minimizer".
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, §3, p. 6 (PDF 7)

import Mathlib
import Definitions.hex_07.hex_8e.Def_PropRankAgg_Utility

open ManipPotential

namespace PropRankAgg

/-- The **Squared Kemeny cost** of an output ranking `▷` for a profile `R` (arXiv:2508.16177v2, §3,
p. 6, PDF 7): `∑_{≻ ∈ ℛ} R(≻) · swap(≻, ▷)²`. -/
def sqkCost {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : ℝ :=
  ∑ p, R p * (swapDist p o : ℝ) ^ 2

/-- `▷` is a ranking the **Squared Kemeny rule** may choose for `R` (arXiv:2508.16177v2, §3, p. 6):
`▷ ∈ SqK(R) = argmin_{▷ ∈ ℛ} ∑_{≻ ∈ ℛ} R(≻) swap(≻, ▷)²`.

**Formalization Note** The paper leaves the tie-breaking unspecified ("the tie-breaking will not
matter for our result"); the rule is encoded as the relation "`▷` is a minimizer", and statements
about `SqK(R)` are made for every minimizer. A minimizer exists for every `R` since `ℛ` is finite. -/
def IsSqKOutput {m : ℕ} (R : Ranking m → ℝ) (o : Ranking m) : Prop :=
  ∀ o' : Ranking m, sqkCost R o ≤ sqkCost R o'

end PropRankAgg


