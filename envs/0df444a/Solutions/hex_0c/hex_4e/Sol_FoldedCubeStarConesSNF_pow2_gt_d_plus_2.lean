-- Prove2me | solution 1 for FoldedCubeStarConesSNF.pow2_gt_d_plus_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:12:56.901084+00:00
-- url     : https://prove2.me/submissions/c2d8dd05-fc6b-49b0-9ffd-a018cd21916c

import Mathlib
theorem solution (d : Nat) (hd : 3 ≤ d) : d + 2 < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega
