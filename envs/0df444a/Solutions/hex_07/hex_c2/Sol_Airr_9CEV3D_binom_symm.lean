-- Prove2me | solution 1 for Airr_9CEV3D.binom_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:53:13.581282+00:00
-- url     : https://prove2.me/submissions/b8b777d7-8025-477b-86c4-98ecd8cd9086

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D
import Theorems.hex_1a.hex_c3.Thm_Airr_9CEV3D_binom_self
import Theorems.hex_a6.hex_0a.Thm_Airr_9CEV3D_binom_zero

open Airr_9CEV3D

theorem solution (m j : Nat) (hjm : j ≤ m) : binom m j = binom m (m - j) := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ m ih =>
    cases j with
    | zero =>
      simp [binom_zero, binom_self]
    | succ j' =>
      rcases Nat.lt_or_eq_of_le hjm with hlt | heq
      · have hsub2 : m + 1 - (j' + 1) = (m - (j' + 1)) + 1 := by omega
        rw [hsub2]
        simp only [binom]
        have hA := ih j' (by omega)
        have hB := ih (j' + 1) (by omega)
        have hdiff : m - j' = (m - (j' + 1)) + 1 := by omega
        rw [hdiff] at hA
        rw [hA, hB, Nat.add_comm]
      · rw [heq, Nat.sub_self, binom_self, binom_zero]
