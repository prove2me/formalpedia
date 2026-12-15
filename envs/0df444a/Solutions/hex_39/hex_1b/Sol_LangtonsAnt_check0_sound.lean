-- Prove2me | solution 1 for LangtonsAnt.check0_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:21.398988+00:00
-- url     : https://prove2.me/submissions/41fb5e84-138a-4809-92cd-4b6e6b86ce81

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_a0.hex_af.Thm_LangtonsAnt_abs_crunFast
import Theorems.hex_ca.hex_80.Thm_LangtonsAnt_certChk_sound
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution {cells : List Cell} {w : Drift} {final : Nat} (h : check0 cells w final = true) :
    ReachesHighway w (ofCells cells) := by
  have hb := mkBlock_ok (crunFast (P * final) (initC cells))
  rw [abs_crunFast, initC_abs] at hb
  have hcert := certChk_sound hb h
  refine ⟨P * final, fun j => ?_⟩
  have key := hcert.highway P_pos j
  rw [← run_add, ← run_add, ← Nat.add_assoc] at key
  exact key
