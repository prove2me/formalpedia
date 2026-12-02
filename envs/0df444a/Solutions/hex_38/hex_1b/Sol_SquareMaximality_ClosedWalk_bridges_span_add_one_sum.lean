-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.bridges_span_add_one_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:37:20.053505+00:00
-- url     : https://prove2.me/submissions/2c11b990-b992-4eea-a362-22c1f3d9bacb

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Theorems.hex_21.hex_af.Thm_SquareMaximality_ClosedWalk_card_oneVisited_eq_oneSpan_add_one
import Theorems.hex_f4.hex_8b.Thm_SquareMaximality_ClosedWalk_bridges_visited_sum

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    ∑ γ ∈ bridges (2 * a), (oneSpan γ + 1) = 2 ^ (2 * a) := by
  calc
    (∑ γ ∈ bridges (2 * a), (oneSpan γ + 1)) =
        ∑ γ ∈ bridges (2 * a), (oneVisited γ).card := by
      apply Finset.sum_congr rfl
      intro γ _
      exact (card_oneVisited_eq_oneSpan_add_one γ).symm
    _ = 2 ^ (2 * a) := bridges_visited_sum a
end SquareMaximality.ClosedWalk
