-- Prove2me | solution 1 for OV96.choose_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:17:27.401326+00:00
-- url     : https://prove2.me/submissions/fc1f4ba7-4820-4019-9b75-758015c55a21

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6
import Theorems.hex_3e.hex_22.Thm_OV96_choose_self

open OV96

theorem solution (n k : Nat) (hk : k ≤ n) : choose n k = choose n (n - k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, choose, choose_self]
    | succ k' =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hk) with hlt | heq
      · have hs : m + 1 - (k' + 1) = (m - k' - 1) + 1 := by omega
        have hs1 : m - k' = (m - k' - 1) + 1 := by omega
        rw [hs]
        simp only [choose]
        have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) (by omega)
        have ha : m - (k' + 1) = m - k' - 1 := by omega
        rw [ha] at h2
        rw [hs1] at h1
        omega
      · subst heq
        have hs : k' + 1 - (k' + 1) = 0 := by omega
        rw [hs, choose_self]; rfl
