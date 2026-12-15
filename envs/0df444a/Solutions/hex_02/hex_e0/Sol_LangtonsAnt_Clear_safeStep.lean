-- Prove2me | solution 1 for LangtonsAnt.Clear.safeStep
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:57.910191+00:00
-- url     : https://prove2.me/submissions/48ddb400-160e-4519-ace3-2c5b339035ab

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

open LangtonsAnt in
theorem solution {L : Leveling} {s : Int} {Q : Nat} {τ : State} (hc : Clear L s Q τ) (k : Nat) (hk : k < Q) :
    Safe L s 1 (run k τ) := by
  rcases hc with hc | hc
  · left
    refine ⟨fun i hi => ?_, ?_⟩
    · have e : i = 0 := by omega
      rw [e]
      exact hc k (by omega)
    · rw [run_one, ← run_succ']
      have := hc (k + 1) hk
      omega
  · right
    intro i hi
    by_cases e : i = 0
    · rw [e]
      exact hc k (by omega)
    · have e1 : i = 1 := by omega
      rw [e1, run_one, ← run_succ']
      exact hc (k + 1) hk
