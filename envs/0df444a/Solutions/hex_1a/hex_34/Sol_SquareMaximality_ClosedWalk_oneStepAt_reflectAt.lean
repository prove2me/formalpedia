-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.oneStepAt_reflectAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:24:08.108177+00:00
-- url     : https://prove2.me/submissions/7499ddb9-b25a-47cf-94cb-b9f9b9481164

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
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
theorem _root_.solution {n σ j : ℕ} (γ : OneWord n) :
    oneStepAt (reflectAt σ γ) j =
      if j < σ then oneStepAt γ j else -oneStepAt γ j := by
  by_cases hjn : j < n
  · by_cases hjσ : j < σ
    · simp [oneStepAt, hjn, hjσ, reflectAt]
    · simp [oneStepAt, hjn, hjσ, reflectAt]
  · simp [oneStepAt, hjn]
end SquareMaximality.ClosedWalk
