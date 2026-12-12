-- Prove2me | solution 1 for IsingPottsLadderV4.potts_transferPow_eq_pottsApplyPow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:46:06.590502+00:00
-- url     : https://prove2.me/submissions/7fc5ba86-0db0-4a7b-8496-3892f521ead9

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_84.hex_eb.Thm_IsingPottsLadderV4_listSum_natStates

open IsingPottsLadderV4

theorem solution (q : Nat) (a b : Int) (g : Nat → Int) (n : Nat) :
    transferPow (natStates q) (pottsMat a b) g n = pottsApplyPow q a b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [transferPow, transferStep, pottsApplyPow, pottsApply]
    rw [ih, listSum_natStates]
