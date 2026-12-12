-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_add_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:56:02.824748+00:00
-- url     : https://prove2.me/submissions/73b28d9e-7938-4d40-ab47-48874162a639

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (a b c : Fin d → Int) →
    dotFin (fun i => a i + b i) c = dotFin a c + dotFin b c
  | 0, _, _, _ => rfl
  | d + 1, a, b, c => by
    simp only [dotFin]
    rw [solution (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ), Int.add_mul]
    omega
