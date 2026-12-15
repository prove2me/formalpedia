-- Prove2me | solution 1 for LangtonsAnt.singleFrom_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:25.031266+00:00
-- url     : https://prove2.me/submissions/388aa78e-eaaa-4f7a-80ac-ec25902fe1c3

import Definitions.hex_5c.hex_8c.Def_LangtonsAnt_CloseState
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_d3.hex_7f.Thm_LangtonsAnt_findSparse_sound
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution : StateSound 0 (fun _ c _ => singleFrom c) := by
  intro ζ c seen t h hc _
  obtain ⟨w, hf⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨D, R, hcert⟩ := findSparse_sound FUELS c none 0 w hf
  rw [hc, ← run_add] at hcert
  refine ⟨w, t + P * D, fun j => ?_⟩
  have key := hcert.highway P_pos j
  rw [← run_add, ← run_add] at key
  have e : t + P * D + (j + P) = t + P * D + j + P := by omega
  rw [e] at key
  exact key
