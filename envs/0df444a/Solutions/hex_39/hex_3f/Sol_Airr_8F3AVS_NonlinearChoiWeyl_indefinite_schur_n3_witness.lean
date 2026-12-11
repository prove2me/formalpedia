-- Prove2me | solution 1 for Airr_8F3AVS.NonlinearChoiWeyl.indefinite_schur_n3_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:41:00.324402+00:00
-- url     : https://prove2.me/submissions/0a538d01-1459-4880-8de4-7c62c6ca3b6e

import Mathlib

theorem solution :
    (4 + (-3) + (-3) + (-3) + 4 + (-3) + (-3) + (-3) + 4 : Int) = -6 ∧
    ∀ x y : Int, 4 * (4 * x * x - 6 * x * y + 4 * y * y) =
      (4 * x - 3 * y) * (4 * x - 3 * y) + 7 * (y * y) ∧
      4 * x * x - 6 * x * y + 4 * y * y ≥ 0 := by
  refine ⟨by norm_num, fun x y => ⟨by ring, by nlinarith [sq_nonneg (4*x-3*y), sq_nonneg y]⟩⟩
