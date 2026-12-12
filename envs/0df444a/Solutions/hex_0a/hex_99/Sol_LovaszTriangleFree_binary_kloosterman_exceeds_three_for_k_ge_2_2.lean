-- Prove2me | solution 2 for LovaszTriangleFree.binary_kloosterman_exceeds_three_for_k_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:45:37.723466+00:00
-- url     : https://prove2.me/submissions/29c43bf3-2d49-4b19-aa36-05f528661fd9

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (k : Nat) (hk : 2 ≤ k) :
    3 * (2 ^ (k + 1) - 1) < 2 ^ k * (2 ^ k + 2) := by
  have hpow : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hmul : 4 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hpow
  rw [h2p, Nat.mul_add]
  omega
