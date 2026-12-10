-- Prove2me | solution 1 for YM192Core.add_four_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:42:31.791189+00:00
-- url     : https://prove2.me/submissions/73f86573-518f-4809-954c-c4764dd65b4c

import Theorems.hex_94.hex_ae.Thm_YM192Core_add_assoc_c
import Theorems.hex_a5.hex_49.Thm_YM192Core_add_comm_c

open YM192Core

theorem solution (a b c d : Nat) : ((a + b) + c) + d = (c + a) + (d + b) :=
  calc ((a + b) + c) + d
    _ = ((b + a) + c) + d := congrArg (fun x => (x + c) + d) (add_comm_c a b)
    _ = (b + (a + c)) + d := congrArg (· + d) (add_assoc_c b a c)
    _ = (b + (c + a)) + d := congrArg (fun x => (b + x) + d) (add_comm_c a c)
    _ = ((c + a) + b) + d := congrArg (· + d) (add_comm_c b (c + a))
    _ = (c + a) + (b + d) := add_assoc_c (c + a) b d
    _ = (c + a) + (d + b) := congrArg ((c + a) + ·) (add_comm_c b d)
