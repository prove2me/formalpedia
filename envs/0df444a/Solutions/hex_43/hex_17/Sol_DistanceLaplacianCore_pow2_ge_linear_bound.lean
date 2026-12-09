-- Prove2me | solution 1 for DistanceLaplacianCore.pow2_ge_linear_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:59:58.562011+00:00
-- url     : https://prove2.me/submissions/a0f3799c-deae-451d-886d-0d6e269cd172

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * d + 2 ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : 3 ≤ k
    · have hk := ih hk3
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · have hk2 : k = 2 := by omega
      subst hk2
      decide
