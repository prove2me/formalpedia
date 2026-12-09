-- Prove2me | solution 1 for YM197.add_le_add_left_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:55:45.563591+00:00
-- url     : https://prove2.me/submissions/95cf168a-f835-4885-b612-f6646508a804

import Theorems.hex_51.hex_70.Thm_YM197_add_comm_z
import Theorems.hex_51.hex_ef.Thm_YM197_add_le_add_right_z

open YM197

theorem solution {a b : Nat} (h : a <= b) (c : Nat) : c + a <= c + b :=
  Eq.ndrec (motive := fun x => x <= c + b)
    (Eq.ndrec (motive := fun y => a + c <= y) (add_le_add_right_z h c) (add_comm_z b c))
    (add_comm_z a c)
