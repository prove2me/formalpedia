-- Prove2me | solution 1 for DistanceLaplacianCore.hypercube_2d_dvd_tr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:01:23.685982+00:00
-- url     : https://prove2.me/submissions/db615e22-b01e-4b2b-9696-9c7441e657e4

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    (2 * d) ∣ (d * 2 ^ (d - 1)) := by
  have hpow : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
    have : d - 1 = (d - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  refine ⟨2 ^ (d - 2), ?_⟩
  rw [Nat.mul_comm 2 d, Nat.mul_assoc]
