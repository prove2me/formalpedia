-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.closedWords_spanY_add_one_sum_eq_spanX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:38:45.554586+00:00
-- url     : https://prove2.me/submissions/d64f38a8-862c-4196-82a3-3dc11f1567d1

import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) :
    (∑ ω ∈ closedWords n, (spanY ω + 1)) =
      ∑ ω ∈ closedWords n, (spanX ω + 1) := by
  calc
    (∑ ω ∈ closedWords n, (spanY ω + 1)) =
        ∑ ω : {ω : Word n // ω ∈ closedWords n}, (spanY ω.1 + 1) :=
      (Finset.sum_coe_sort _ _).symm
    _ = ∑ ω : {ω : Word n // ω ∈ closedWords n}, (spanX ω.1 + 1) := by
      apply Fintype.sum_equiv (swapClosedWordEquiv n)
      intro ω
      change spanY ω.1 + 1 = spanX (swapWord ω.1) + 1
      rw [spanX_swapWord]
    _ = ∑ ω ∈ closedWords n, (spanX ω + 1) :=
      Finset.sum_coe_sort (closedWords n) (fun ω => spanX ω + 1)
end SquareMaximality.ClosedWalk
