-- Prove2me | solution 1 for YM200.lt_of_add_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:09:08.000609+00:00
-- url     : https://prove2.me/submissions/2bd3c96c-6812-4f35-8e82-317d7b7080bf

import Theorems.hex_5b.hex_0b.Thm_YM200_le_add_right_z

open YM200

theorem solution {a b : Nat} (k : Nat) (h : Nat.succ a + k = b) : a < b :=
  Eq.ndrec (motive := fun x => Nat.succ a <= x) (le_add_right_z (Nat.succ a) k) h
