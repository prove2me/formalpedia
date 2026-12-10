-- Prove2me | solution 1 for Immanant3CycleRG.component_excess_pos_of_other
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:59:38.048416+00:00
-- url     : https://prove2.me/submissions/d1e54446-bc23-4146-9959-12da7413413c

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e)
    (hother : 4 ≤ V ∨ V ≤ e) :
    1 ≤ 3 * e - 2 * V := by
  rcases hother with h4 | hcyc <;> omega
