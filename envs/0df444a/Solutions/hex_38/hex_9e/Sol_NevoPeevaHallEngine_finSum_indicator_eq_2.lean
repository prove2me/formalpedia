-- Prove2me | solution 2 for NevoPeevaHallEngine.finSum_indicator_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:01:27.128066+00:00
-- url     : https://prove2.me/submissions/f2a9e72f-7ba4-46c0-a583-ccdc921ef04d

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_8c.hex_d7.Thm_NevoPeevaHallEngine_finSum_eq_of_pointwise
import Theorems.hex_8c.hex_49.Thm_NevoPeevaHallEngine_finSum_zero

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (v0 : Fin n) (w : Int),
      finSum n (fun v => cond (v == v0) w 0) = w
  | 0, v0, _ => absurd v0.isLt (Nat.not_lt_zero _)
  | k + 1, ⟨v, hv⟩, w => by
      simp only [finSum]
      if hvk : v = k then
        subst hvk
        have hpt : ∀ i : Fin v,
            cond ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) == ⟨v, hv⟩) w 0 = 0 := by
          intro i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (v + 1)) ≠ ⟨v, hv⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [beq_false_of_ne hne]; rfl
        rw [finSum_eq_of_pointwise v _ (fun _ => 0) hpt, finSum_zero v, beq_self_eq_true]
        simp
      else
        have hlt : v < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hv) hvk
        have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨v, hv⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have heq : finSum k (fun i : Fin k => cond ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) == ⟨v, hv⟩) w 0) =
            finSum k (fun i : Fin k => cond (i == ⟨v, hlt⟩) w 0) := by
          apply finSum_eq_of_pointwise
          intro i
          if hi : i = ⟨v, hlt⟩ then
            subst hi
            have h1 : ((⟨v, Nat.lt_succ_of_lt hlt⟩ : Fin (k + 1)) == ⟨v, hv⟩) = true := by
              exact beq_iff_eq.mpr rfl
            rw [h1, beq_self_eq_true]
          else
            have hne2 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)) ≠ ⟨v, hv⟩ := by
              intro h
              apply hi
              have hval : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1)).val = (⟨v, hv⟩ : Fin (k + 1)).val := congrArg Fin.val h
              exact Fin.ext hval
            rw [beq_false_of_ne hi, beq_false_of_ne hne2]
        rw [heq, solution k ⟨v, hlt⟩ w, beq_false_of_ne hne]
        simp
