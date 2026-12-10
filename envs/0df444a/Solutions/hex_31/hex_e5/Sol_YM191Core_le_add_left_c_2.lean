-- Prove2me | solution 2 for YM191Core.le_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:33:02.042496+00:00
-- url     : https://prove2.me/submissions/7494c9d9-6f5c-4c49-b505-06604e6e671f

import Theorems.hex_6a.hex_80.Thm_YM191Core_add_comm_c
import Theorems.hex_93.hex_b4.Thm_YM191Core_le_add_right_c

open YM191Core

theorem solution (a b : Nat) : b ≤ a + b :=
  Eq.subst (motive := fun x => b ≤ x) (add_comm_c b a) (le_add_right_c b a)
