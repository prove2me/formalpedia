-- Prove2me | solution 1 for LangtonsAnt.ofCells_congr
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:07.110978+00:00
-- url     : https://prove2.me/submissions/52860a56-f3b9-495a-ba1e-5934551ec433

import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains

open LangtonsAnt in
theorem solution {l l' : List Cell} (h : ∀ z, z ∈ l ↔ z ∈ l') : ofCells l = ofCells l' := by
  apply State.ext
  · funext z
    show decide (z ∈ l) = decide (z ∈ l')
    exact decide_eq_decide.mpr (h z)
  · rfl
  · rfl
