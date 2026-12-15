-- Prove2me | solution 1 for LangtonsAnt.run_stretchN_safe
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:18.954346+00:00
-- url     : https://prove2.me/submissions/319d01d6-e417-4bac-8b6d-7af22dcf6347

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_2a.hex_36.Thm_LangtonsAnt_run_stretchN_high
import Theorems.hex_ea.hex_1a.Thm_LangtonsAnt_run_stretchN_low

open LangtonsAnt in
theorem solution {L : Leveling} {s : Int} {k : Nat} {σ : State} (h : Safe L s k σ) (n : Nat) :
    run k (stretchN L s n σ) = stretchN L s n (run k σ) := by
  rcases h with ⟨h1, h2⟩ | h
  · exact run_stretchN_low L s k n σ h1 h2
  · exact run_stretchN_high L s k n σ h
