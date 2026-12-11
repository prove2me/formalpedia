-- Prove2me | solution 2 for Airr_9CEV3D.hamming_shift_weight_ge2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:55:59.876787+00:00
-- url     : https://prove2.me/submissions/79598869-f99a-405a-94fe-6b9e764fe994

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (n q : Nat) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    (0 + 1) % q ≠ 0 ∧ n - 1 ≥ 2 := by
  constructor
  · have hlt : 1 < q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · omega
