-- Prove2me | solution 1 for LangtonsAnt.crun_fst
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:32:01.682562+00:00
-- url     : https://prove2.me/submissions/ee88d32a-69b8-464b-b61d-e54d8a185c50

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_f1.hex_dd.Thm_LangtonsAnt_abs_cstep

open LangtonsAnt in
theorem solution : ∀ (n : Nat) (c : CSt), (crun n c).1.abs = run n c.abs
| 0, _ => rfl
  | n + 1, c => by
    show (crun n (cstep c)).1.abs = run n (step c.abs)
    rw [solution n (cstep c), abs_cstep]
