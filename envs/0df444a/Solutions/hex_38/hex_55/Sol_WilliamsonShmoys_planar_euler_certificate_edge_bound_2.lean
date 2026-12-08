-- Prove2me | solution 2 for WilliamsonShmoys.planar_euler_certificate_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:17.960176+00:00
-- url     : https://prove2.me/submissions/9fe3adbf-ccea-4ebb-b9dd-ba194b8306ac

import Mathlib

set_option autoImplicit false
theorem solution
    (n m f : Nat)
    (hn : 3 ≤ n)
    (heuler : (n : Int) - (m : Int) + (f : Int) = 2)
    (hfaces : 3 * f ≤ 2 * m) :
    m ≤ 3 * n - 6 := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
