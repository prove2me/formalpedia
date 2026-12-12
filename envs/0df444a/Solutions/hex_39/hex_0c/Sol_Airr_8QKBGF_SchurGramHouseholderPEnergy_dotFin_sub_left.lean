-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:54:26.279035+00:00
-- url     : https://prove2.me/submissions/b3ffb10e-2cec-454e-8106-d13c1fbaaea9

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (a b c : Fin d → Int) →
    dotFin (fun i => a i - b i) c = dotFin a c - dotFin b c := by
  intro d
  induction d with
  | zero =>
    intro a b c
    simp [dotFin]
  | succ d ih =>
    intro a b c
    simp only [dotFin]
    rw [ih (fun i : Fin d => a i.succ) (fun i : Fin d => b i.succ)
      (fun i : Fin d => c i.succ), Int.sub_mul]
    omega
