-- Prove2me | solution 2 for BinaryTrinomials.T03_M_mod_eight_eq_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:08:57.177782+00:00
-- url     : https://prove2.me/submissions/181b1f8c-b8f6-4720-945b-280a009d22ea

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_6b.hex_2f.Thm_BinaryTrinomials_pow4_add2

open BinaryTrinomials

theorem solution (k : Nat) (hk : 2 ≤ k) : M_mod k % 8 = 3 := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ j =>
      unfold M_mod
      rw [pow4_add2 j]
      omega
