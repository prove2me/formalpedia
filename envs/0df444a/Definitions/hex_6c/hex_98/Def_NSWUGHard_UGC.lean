-- Prove2me | Definitions.hex_6c.hex_98.Def_NSWUGHard_UGC
-- name    : NSWUGHard_UGC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:36.295346+00:00
-- url     : https://prove2.me/theorems/6c98eb7c-e0a6-527c-b472-dec0fa459b44
-- title:
--   Conjecture 2.1 (Unique Games Conjecture), bi-regular form
-- statement:
--   **Conjecture 2.1.** For every $\delta>0$ there is a positive constant $R$ such that, given a unique games instance with label set $[R]$ whose graph is left and right regular, it is NP-hard to distinguish the YES case (some $A'\subseteq A$ with $|A'|\ge(1-\delta)|A|$ and a labeling satisfying every edge at $A'$) from the NO case (no labeling satisfies a $\delta$ fraction of the edges). This is the only hypothesis of Theorems 1.1, 1.2, 1.3 and 4.1.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Conjecture 2.1, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_b0.hex_52.Def_NSWUGHard_UniqueGames

noncomputable section
open Classical

namespace NSWUGHard

/-- **Conjecture 2.1 (Unique Games Conjecture)**, arXiv:2605.27098v2, p. 8, in the printed form:
for every `δ > 0` there is a positive constant `R` such that, given a unique games instance
`(A ∪ B, E, Π, [R])` whose graph is left and right regular ("Moreover, we can assume the graph
is both left and right regular"), it is NP-hard to distinguish the YES case (some `A' ⊆ A` with
`|A'| ≥ (1 − δ)|A|` and a labeling satisfying every edge at `A'`) from the NO case (no labeling
satisfies a `δ` fraction of the edges). -/
def UGC : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, 0 < R ∧
    PromiseNPHard {w | ∃ L : UGInstance, L.R = R ∧ L.IsBiregular ∧ L.Yes δ ∧ w = L.enc}
      {w | ∃ L : UGInstance, L.R = R ∧ L.IsBiregular ∧ L.No δ ∧ w = L.enc}

end NSWUGHard


