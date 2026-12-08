-- Prove2me | solution 2 for WilliamsonShmoys.euler_face_degree_edge_bound__p2m_1292968f_ac05_4a25_979d_3851b390bd91_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:53.192697+00:00
-- url     : https://prove2.me/submissions/97790f14-c615-48fd-9d67-fc68e6fd7196

import Mathlib
theorem solution
    (n m e s : ℕ)
    (hEuler : n + m = e + 2)
    (hSum : s = 2 * e)
    (hFaces : 3 * m ≤ s) :
    e + 6 ≤ 3 * n := by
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
