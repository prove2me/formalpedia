-- Prove2me | solution 2 for WilliamsonShmoys.face_count_arithmetic__p2m_dbcd4af9_e055_47f7_910a_a01842a93823_a2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:23.599274+00:00
-- url     : https://prove2.me/submissions/da0e9aa4-edfd-4d98-93d5-0b32d1335617

import Mathlib
theorem solution
    (n m f : ℕ)
    (hEuler : n + f = m + 2)
    (hFaceLength : 3 * f <= 2 * m) :
    m + 6 <= 3 * n := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
