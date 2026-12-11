-- Prove2me | solution 2 for SrgQuantumRicciMasterEquation.sporadic_srg_parabola_tower
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:58:24.06038+00:00
-- url     : https://prove2.me/submissions/0dc55a96-ea2d-4ffb-a2c9-6fc4e04afd10

import Mathlib
theorem solution :
    let sat (v k lam mu : Int) := (2 * k * mu - 4 * k + 4 * mu - lam * lam) * v > 4 * mu
    sat 27 16 10 8 ∧
    sat 112 30 2 10 ∧
    sat 275 112 30 56 ∧
    sat 1782 416 100 96 ∧
    sat 2300 891 378 324 ∧
    sat 3510 693 180 126 := by
  intro sat
  simp only [sat]
  norm_num
