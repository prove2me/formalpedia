-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.onePosition_reflectAt_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:25:04.505415+00:00
-- url     : https://prove2.me/submissions/36782096-9226-4d41-a5d1-dc1ea74c19b5

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_1a.hex_34.Thm_SquareMaximality_ClosedWalk_oneStepAt_reflectAt
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply


attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ t : ℕ} (γ : OneWord n) (ht : t ≤ σ) :
    onePosition (reflectAt σ γ) t = onePosition γ t := by
  simp only [onePosition]
  apply Finset.sum_congr rfl
  intro j hj
  have hjt : j < t := Finset.mem_range.mp hj
  rw [oneStepAt_reflectAt, if_pos (by omega)]
end SquareMaximality.ClosedWalk
