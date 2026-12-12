-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:00:02.170648+00:00
-- url     : https://prove2.me/submissions/b77f734c-8896-4e09-a56f-46c75f5c7440

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (b : Fin d → Int) →
    dotFin (fun _ => 0) b = 0
  | 0, _ => rfl
  | d + 1, b => by
    simp only [dotFin, Int.zero_mul, Int.zero_add]
    exact solution (fun i => b i.succ)
