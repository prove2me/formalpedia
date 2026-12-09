-- Prove2me | solution 1 for YM194Core.add_swap23
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:58:15.644627+00:00
-- url     : https://prove2.me/submissions/ad191f1d-53d9-45bc-bd49-61a6669d780a

import Theorems.hex_3d.hex_0e.Thm_YM194Core_add_assoc_c
import Theorems.hex_c4.hex_54.Thm_YM194Core_add_comm_c

open YM194Core

theorem solution (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = ((a + b) + c) + d := (add_assoc_c (a + b) c d).symm
    _ = (a + (b + c)) + d := congrArg (· + d) (add_assoc_c a b c)
    _ = (a + (c + b)) + d := congrArg (fun x => (a + x) + d) (add_comm_c b c)
    _ = ((a + c) + b) + d := congrArg (· + d) (add_assoc_c a c b).symm
    _ = (a + c) + (b + d) := add_assoc_c (a + c) b d
