-- Prove2me | Definitions.hex_e0.hex_d5.Def_PropRankAgg_laterCands
-- name    : PropRankAgg_laterCands
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:46.374005+00:00
-- url     : https://prove2.me/theorems/e0d559af-0039-5fa3-a674-7af670c52032
-- title:
--   Remaining candidates $X_i = \{x_i, \dots, x_m\}$ of a sequential rule's output
-- statement:
--   For an output ranking $\rhd = x_1, \dots, x_m$ built by a sequential rule, $X_i = \{x_i, \dots, x_m\}$ is the set of candidates not yet placed before round $i$.
--
--   **Formalization Note** Candidates are `Fin m` ($x_j$ is index $j-1$) and rankings are the published `ManipPotential.Ranking m` (a permutation of `Fin m` read as a position map; $x \succ y$ iff `ManipPotential.Ranking.Prefers`, i.e. $r(x) < r(y)$). Rounds are indexed from $0$: `laterCands o k` is $X_{k+1}$, the candidates at 0-based positions $\ge k$.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, §2, p. 4 (PDF 5); §4, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_d8.hex_69.Def_ManipPotential_Ranking_Prefers

open ManipPotential

namespace PropRankAgg

/-- The candidates still available in round `k + 1` of a sequential rule whose output ranking is
`o = x₁, …, x_m`: `X_{k+1} = {x_{k+1}, …, x_m}`, i.e. the candidates at 0-based positions `≥ k`
(Lederer, *Proportional Representation in Rank Aggregation*, arXiv:2508.16177v2, §4, p. 8 and
p. 10, PDF 9 and 11, where `X_i = {x_i, …, x_m}` with 1-based `i`).

**Formalization Note** Candidates are `Fin m` and rankings are the published
`ManipPotential.Ranking m = Equiv.Perm (Fin m)`, read as position maps (`o x` is the 0-based position
of `x`; this enumerates all `m!` strict linear orders, the paper's `ℛ`, §2, p. 4), with
`x ≻ y` iff `ManipPotential.Ranking.Prefers r x y`, i.e. `r x < r y`. Rounds are indexed from `0`
internally: `laterCands o k` is the paper's `X_{k+1}`, and the candidate at 1-based position `k + 1`
of `o` is `o.symm ⟨k, _⟩`. -/
def laterCands {m : ℕ} (o : Ranking m) (k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun y => k ≤ (o y : ℕ))

end PropRankAgg


