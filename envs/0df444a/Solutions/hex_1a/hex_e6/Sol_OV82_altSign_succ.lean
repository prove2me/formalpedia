-- Prove2me | solution 1 for OV82.altSign_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:39:26.931287+00:00
-- url     : https://prove2.me/submissions/8a20f767-59b0-47e0-b836-11c58c2c59a0

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (k : Nat) : altSign (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have : (k+1) % 2 = 1 := by omega
    simp [h, this]
  · have : (k+1) % 2 = 0 := by omega
    have h1 : k % 2 = 1 := by omega
    simp [h1, this]
