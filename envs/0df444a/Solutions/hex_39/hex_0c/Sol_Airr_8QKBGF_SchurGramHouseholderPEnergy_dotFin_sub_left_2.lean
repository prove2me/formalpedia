-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:56:19.47823+00:00
-- url     : https://prove2.me/submissions/d2937ef2-cac7-4c7d-9a01-bbb63e76d7e2

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (a b c : Fin d → Int) →
    dotFin (fun i => a i - b i) c = dotFin a c - dotFin b c
  | 0, _, _, _ => rfl
  | d + 1, a, b, c => by
    simp only [dotFin]
    rw [solution (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ), Int.sub_mul]
    omega
