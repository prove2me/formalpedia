-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm2_v_monotonicity_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:50:16.852049+00:00
-- url     : https://prove2.me/submissions/568beb2f-6454-4a0b-aeaa-b539d94e37f0

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution (lam0 lam1 v : Int)
    (hlam : lam1 ≤ lam0) (hv : 0 ≤ v) :
    lam1 * lam0 + v * lam1 ≤ lam1 * lam0 + v * lam0 := by
  have : v * lam1 ≤ v * lam0 := Int.mul_le_mul_of_nonneg_left hlam hv
  omega
