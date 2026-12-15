-- Prove2me | solution 1 for LangtonsAnt.findHighway_period
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:19.9909+00:00
-- url     : https://prove2.me/submissions/200ddf4a-a361-463d-949b-def014fbed5d

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_82.hex_12.Thm_LangtonsAnt_findHighway_sound
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution {cells : List Cell} {fuel F : Nat} {w : Drift}
    (h : findHighway fuel 0 (initC cells) none = some (F, w)) :
    ∀ j, (run (P * F + j + P) (ofCells cells)).pos = (run (P * F + j) (ofCells cells)).pos + w.vec := by
  obtain ⟨D, e, R, hc⟩ := findHighway_sound fuel 0 (initC cells) none F w h
  have eF : D = F := by omega
  rw [eF, initC_abs] at hc
  intro j
  have key := hc.highway P_pos j
  rw [← run_add, ← run_add, ← Nat.add_assoc] at key
  exact key
