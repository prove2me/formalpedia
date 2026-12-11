-- Prove2me | solution 1 for CrissCrossDeletion.T11_rectangular_parity_redundancy_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:31:12.966115+00:00
-- url     : https://prove2.me/submissions/a14ed4f1-ce62-47de-803b-55ddb7468bb9

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (m n : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m * n = (m - 1) * (n - 1) + (m + n - 1) := by
  cases m with
  | zero => omega
  | succ a =>
    cases n with
    | zero => omega
    | succ b =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
