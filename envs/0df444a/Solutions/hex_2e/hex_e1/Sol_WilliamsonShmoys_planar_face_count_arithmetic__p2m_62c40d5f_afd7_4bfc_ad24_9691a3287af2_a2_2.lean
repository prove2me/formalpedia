-- Prove2me | solution 2 for WilliamsonShmoys.planar_face_count_arithmetic__p2m_62c40d5f_afd7_4bfc_ad24_9691a3287af2_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:35.413714+00:00
-- url     : https://prove2.me/submissions/d9b485ae-1f0a-45e0-9368-27e38bdbf270

import Mathlib

set_option autoImplicit false
theorem solution (n m f : ℕ) (hn : 3 ≤ n) (heuler : n + f = m + 2)
    (hdegree : 3 * f ≤ 2 * m) :
    m + 6 ≤ 3 * n := by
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
