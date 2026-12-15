-- Prove2me | solution 1 for LangtonsAnt.nearSeen_first
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:24.577813+00:00
-- url     : https://prove2.me/submissions/6b60e7a3-47bb-4193-95bc-90cbf2907164

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
import Theorems.hex_a8.hex_cf.Thm_LangtonsAnt_crunFast_blank_pos
import Theorems.hex_97.hex_c0.Thm_LangtonsAnt_crun_snd
import Theorems.hex_97.hex_52.Thm_LangtonsAnt_exists_of_mem_posList
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs

open LangtonsAnt in
theorem solution {t : Nat} (hfirst : ∀ s, s < t → bpos s ≠ bpos t) : nearSeen t = false := by
  unfold nearSeen
  apply decide_eq_false
  intro hm
  rw [crun_snd, initC_abs, crunFast_blank_pos] at hm
  obtain ⟨j, hj, e⟩ := exists_of_mem_posList t _ _ hm
  exact hfirst j hj e
