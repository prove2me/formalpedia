-- Prove2me | solution 1 for DistanceLaplacianCore.hypercube_dq_even_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:00:49.421943+00:00
-- url     : https://prove2.me/submissions/315397dd-2efd-4300-b83a-cca7eceff5f7

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP
import Theorems.hex_43.hex_17.Thm_DistanceLaplacianCore_pow2_ge_linear_bound

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 4 ≤ d) :
    2 + (d - 2) + 1 + (2 ^ d - 2 * d - 2) + 1 + (d - 1) + 1 = 2 ^ d := by
  have h := pow2_ge_linear_bound d (by omega)
  omega
