-- Prove2me | solution 2 for WilliamsonShmoys.euler_face_edge_arithmetic__p2m_8e79e615_ce68_4197_8611_7fa93173a04e_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:35.223493+00:00
-- url     : https://prove2.me/submissions/6520fe18-91ac-4320-9c45-1a3c8ca4a5cf

import Mathlib
theorem solution (n e f : ℕ)
    (hn : 3 ≤ n)
    (heuler : n + f = e + 2)
    (hfaces : 3 * f ≤ 2 * e) :
    e ≤ 3 * n - 6 := by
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
