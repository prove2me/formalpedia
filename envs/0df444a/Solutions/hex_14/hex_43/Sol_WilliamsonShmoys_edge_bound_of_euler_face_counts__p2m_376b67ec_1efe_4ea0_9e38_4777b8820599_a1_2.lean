-- Prove2me | solution 2 for WilliamsonShmoys.edge_bound_of_euler_face_counts__p2m_376b67ec_1efe_4ea0_9e38_4777b8820599_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:42.864434+00:00
-- url     : https://prove2.me/submissions/6cd96297-18d2-4252-afbd-98ffc88a4b82

import Mathlib
theorem solution
    (n m f : ℕ)
    (hEuler : n + f = m + 2)
    (hfaces : 3 * f ≤ 2 * m)
    (hn : 3 ≤ n) :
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
