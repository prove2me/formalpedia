-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_min_ge_one_hundred_thousand_one_b
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-07T04:28:30.070242+00:00
-- url     : https://prove2.me/submissions/7fa3763f-eec3-4208-9b65-4527cb9aadfe

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Theorems.hex_39.hex_0e.Thm_CollatzFrontier_syracuse_cycle_min_ge_one_hundred_thousand_one

open Nat

set_option autoImplicit false

theorem solution (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 100001 ≤ m :=
  CollatzFrontier.syracuse_cycle_min_ge_one_hundred_thousand_one m p hm hmne hmodd hmin
