-- Prove2me | solution 1 for YM188.my_add_add_add_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:43:17.995752+00:00
-- url     : https://prove2.me/submissions/e605e9a2-0b19-478b-b846-4cc3cea440b1

import Theorems.hex_a9.hex_c2.Thm_YM188_my_add_assoc
import Theorems.hex_9f.hex_d3.Thm_YM188_my_add_left_comm

open YM188

theorem solution (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  Eq.trans (my_add_assoc a b (c + d))
    (Eq.trans (congrArg (fun x => a + x) (my_add_left_comm b c d))
      (Eq.symm (my_add_assoc a c (b + d))))
