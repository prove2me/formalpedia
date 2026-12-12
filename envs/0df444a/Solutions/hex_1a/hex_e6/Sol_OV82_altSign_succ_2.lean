-- Prove2me | solution 2 for OV82.altSign_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:42:19.728038+00:00
-- url     : https://prove2.me/submissions/78ccef8c-4635-4102-aa59-287182adebe4

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have h1 : (k + 1) % 2 = 1 := by omega
    simp [hk, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [hk, h1]
