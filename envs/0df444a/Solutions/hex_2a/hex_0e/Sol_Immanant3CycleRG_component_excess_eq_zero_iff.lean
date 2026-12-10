-- Prove2me | solution 1 for Immanant3CycleRG.component_excess_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:59:21.327348+00:00
-- url     : https://prove2.me/submissions/b280f800-230e-46c2-9c2c-4fcd78912b74

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e) :
    (3 * e - 2 * V = 0) ↔ (V = 3 ∧ e = 2) := by
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩; omega
