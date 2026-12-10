-- Prove2me | solution 1 for Immanant3CycleRG.global_graph_excess_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:59:54.853368+00:00
-- url     : https://prove2.me/submissions/c7c957df-e87f-4170-bdff-4dac4e2c8f21

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (v n2 n_other : Int) (hcap : n2 ≤ v) (hoth : 0 ≤ n_other) :
    -v ≤ -n2 + n_other ∧ (-n2 + n_other = -v ↔ n2 = v ∧ n_other = 0) := by
  refine ⟨by omega, ?_⟩
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩; omega
