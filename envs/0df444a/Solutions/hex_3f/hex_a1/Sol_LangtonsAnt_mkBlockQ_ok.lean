-- Prove2me | solution 1 for LangtonsAnt.mkBlockQ_ok
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:27.007905+00:00
-- url     : https://prove2.me/submissions/5c7c2cea-fab1-4ea6-950e-61bb3ed74895

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
import Theorems.hex_29.hex_e2.Thm_LangtonsAnt_crun_fst
import Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd

open LangtonsAnt in
theorem solution (q : Nat) (c : CSt) : (mkBlockQ q c).OkQ q c.abs where
  start := rfl
  stop := crun_fst q c
  ps := crun_snd q c
  blk := fun z h => mem_toList_of_contains c.black z h
  blk' := fun z h => by
    have e : (run q c.abs).col z = (crun q c).1.black.contains z := by rw [← crun_fst q c]; rfl
    rw [e] at h
    exact mem_toList_of_contains _ z h
