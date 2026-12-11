-- Prove2me | solution 1 for VariationalFreeEnergyCerts.mul_two_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:37:23.595361+00:00
-- url     : https://prove2.me/submissions/8396730f-04df-4b27-a8e2-a8c2cefe390d

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z
import Theorems.hex_97.hex_ed.Thm_VariationalFreeEnergyCerts_add_mul_pure

open VariationalFreeEnergyCerts

theorem solution (n : Nat) : n * 2 = 2 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (add_mul_pure k 1 2).trans (congrArg (fun x => x + 2) ih)
