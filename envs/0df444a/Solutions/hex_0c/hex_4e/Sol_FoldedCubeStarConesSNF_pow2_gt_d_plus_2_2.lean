-- Prove2me | solution 2 for FoldedCubeStarConesSNF.pow2_gt_d_plus_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:15:41.857855+00:00
-- url     : https://prove2.me/submissions/b8b2826a-96e8-4f84-b330-72b190df0e2c

theorem solution (d : Nat) (hd : 3 ≤ d) : d + 2 < 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 3 ≤ k then
      have h1 : k + 2 < 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    else
      have hk2 : k = 2 := by omega
      subst hk2
      decide
