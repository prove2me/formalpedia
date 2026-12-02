-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.exists_hit_of_nonneg_of_le_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:27:33.897882+00:00
-- url     : https://prove2.me/submissions/39fae937-88e0-4f67-8dc9-2caee8b0660a

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_82.hex_77.Thm_SquareMaximality_ClosedWalk_onePosition_dropLast
import Theorems.hex_76.hex_3e.Thm_SquareMaximality_ClosedWalk_oneEndpoint_dropLast
import Theorems.hex_b9.hex_92.Thm_SquareMaximality_ClosedWalk_onePosition_succ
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
theorem _root_.solution {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : 0 ≤ k) (hle : k ≤ oneEndpoint γ) :
    ∃ t ≤ n, onePosition γ t = k := by
  induction n with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      have hend : oneEndpoint γ = 0 := by
        rw [oneEndpoint, onePosition_zero]
      rw [onePosition_zero]
      omega
  | succ n ih =>
      by_cases hprefix : k ≤ onePosition γ n
      · have hle' : k ≤ oneEndpoint (dropLast γ) := by
          rwa [oneEndpoint_dropLast]
        rcases ih (dropLast γ) hle' with ⟨t, ht, hhit⟩
        exact ⟨t, by omega, (onePosition_dropLast γ ht).symm.trans hhit⟩
      · have hstep := onePosition_succ γ (Nat.lt_succ_self n)
        have hsign : signValue (γ ⟨n, Nat.lt_succ_self n⟩) = 1 ∨
            signValue (γ ⟨n, Nat.lt_succ_self n⟩) = -1 := by
          cases γ ⟨n, Nat.lt_succ_self n⟩ <;> simp
        have hend : oneEndpoint γ = onePosition γ (n + 1) := rfl
        refine ⟨n + 1, le_rfl, ?_⟩
        rcases hsign with hsign | hsign <;> rw [hstep, hsign]
        · omega
        · omega
end SquareMaximality.ClosedWalk
