-- Prove2me | solution 1 for LangtonsAnt.leaf_sound_of
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:27.534727+00:00
-- url     : https://prove2.me/submissions/fdc468c3-8cb1-4874-811e-97699e19eabb

import Definitions.hex_a6.hex_b4.Def_LangtonsAnt_FastLines
import Theorems.hex_4d.hex_68.Thm_LangtonsAnt_lineBox_at
import Theorems.hex_30.hex_3e.Thm_LangtonsAnt_ofCells_congr
import Theorems.hex_0e.hex_f9.Thm_LangtonsAnt_sameB_at

open LangtonsAnt in
theorem solution {ok : Line → Bool} (hok : LineSound ok) {k : Nat} {B : Box} {l : Line} {us : List Use}
    (h : leafFits k B l us = true) (hl : ok l = true) (ν : Nat → Nat) : Good (boxAt B ν) := by
  unfold leafFits at h
  rw [Bool.and_eq_true] at h
  have hm : ofCells (boxAt B ν) = memberL (useNu us ν) (specs0 0 l.ds) l.cells := by
    rw [ofCells_congr (sameB_at h.2 ν), lineBox_at k us ν h.1]
    rfl
  show ∃ w, ReachesHighway w (ofCells (boxAt B ν))
  rw [hm]
  exact ⟨l.w, hok l hl _⟩
