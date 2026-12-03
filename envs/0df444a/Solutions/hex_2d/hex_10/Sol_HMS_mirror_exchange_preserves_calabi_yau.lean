-- Prove2me | solution 1 for HMS.mirror_exchange_preserves_calabi_yau
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:51:05.078349+00:00
-- url     : https://prove2.me/submissions/0931ed7b-01bb-425c-9504-f35a71f4fa20

import Definitions.hex_43.hex_2e.Def_HMS

set_option autoImplicit false

theorem solution (n : ℕ) (h : ℕ → ℕ → ℕ)
    (hcy : HMS.IsCalabiYauDiamond n h) :
    HMS.IsCalabiYauDiamond n (HMS.mirrorDiamond n h) := by
  intro p q hp hq
  exact hcy (n - p) q (Nat.sub_le n p) hq
