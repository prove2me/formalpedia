-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.onePosition_takeOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:32:32.640167+00:00
-- url     : https://prove2.me/submissions/974d17fc-d90d-408b-9b09-6681fc606c9f

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Theorems.hex_f3.hex_a7.Thm_SquareMaximality_ClosedWalk_oneStepAt_takeOne
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n t u : ℕ} (γ : OneWord n) (ht : t ≤ n) (hu : u ≤ t) :
    onePosition (takeOne γ ht) u = onePosition γ u := by
  simp only [onePosition]
  apply Finset.sum_congr rfl
  intro j hj
  exact oneStepAt_takeOne γ ht (by have := Finset.mem_range.mp hj; omega)
end SquareMaximality.ClosedWalk
