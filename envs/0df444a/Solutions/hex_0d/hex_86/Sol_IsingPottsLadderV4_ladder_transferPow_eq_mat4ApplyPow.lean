-- Prove2me | solution 1 for IsingPottsLadderV4.ladder_transferPow_eq_mat4ApplyPow
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:45:19.88754+00:00
-- url     : https://prove2.me/submissions/029ab3df-9c1d-4432-99b0-022363a12164

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (K : Fin 4 → Fin 4 → Int) (g : Fin 4 → Int) (n : Nat) :
    transferPow fin4States K g n = mat4ApplyPow K g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [transferPow, mat4ApplyPow, ih]
    funext i
    simp only [transferStep, fin4States, listSum, mat4Apply, Int.add_zero, Int.add_assoc]
