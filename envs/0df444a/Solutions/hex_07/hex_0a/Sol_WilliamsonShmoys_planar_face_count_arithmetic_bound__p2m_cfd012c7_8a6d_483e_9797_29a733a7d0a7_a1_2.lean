-- Prove2me | solution 2 for WilliamsonShmoys.planar_face_count_arithmetic_bound__p2m_cfd012c7_8a6d_483e_9797_29a733a7d0a7_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:38.160196+00:00
-- url     : https://prove2.me/submissions/2a9b110c-2740-41f2-9cb3-4b79c622717f

import Mathlib
theorem solution (n m : ℕ) (hn : 3 ≤ n) (f : ℤ) (heuler : (n : ℤ) - (m : ℤ) + f = 2) (hinc : 3 * f ≤ 2 * (m : ℤ)) : m ≤ 3 * n - 6 := by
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
