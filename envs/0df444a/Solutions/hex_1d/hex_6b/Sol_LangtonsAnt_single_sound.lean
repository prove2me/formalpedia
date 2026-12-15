-- Prove2me | solution 1 for LangtonsAnt.single_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:20.510891+00:00
-- url     : https://prove2.me/submissions/6d995508-0820-458e-a85d-c462d7b569f5

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_d3.hex_7f.Thm_LangtonsAnt_findSparse_sound
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution {cells : List Cell} (h : single cells = true) : Good cells := by
  obtain ⟨w, hf⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨D, R, hc⟩ := findSparse_sound FUEL (initC cells) none 0 w hf
  rw [initC_abs] at hc
  refine ⟨w, P * D, fun j => ?_⟩
  have key := hc.highway P_pos j
  rw [← run_add, ← run_add, ← Nat.add_assoc] at key
  exact key
