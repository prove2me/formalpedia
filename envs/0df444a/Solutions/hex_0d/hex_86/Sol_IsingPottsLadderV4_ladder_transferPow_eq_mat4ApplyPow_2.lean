-- Prove2me | solution 2 for IsingPottsLadderV4.ladder_transferPow_eq_mat4ApplyPow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:47:51.589748+00:00
-- url     : https://prove2.me/submissions/e1d74691-87ce-41c9-a0c8-60e7ac49ae72

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (K : Fin 4 → Fin 4 → Int) (g : Fin 4 → Int) (n : Nat) :
    transferPow fin4States K g n = mat4ApplyPow K g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [transferPow, transferStep, mat4ApplyPow, mat4Apply]
    rw [ih]
    simp only [fin4States, listSum]; omega
