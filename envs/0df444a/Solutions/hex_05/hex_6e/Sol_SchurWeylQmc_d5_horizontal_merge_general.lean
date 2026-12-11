-- Prove2me | solution 1 for SchurWeylQmc.d5_horizontal_merge_general
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:06:48.596992+00:00
-- url     : https://prove2.me/submissions/63fe7f85-78d2-428e-b70e-849f0d5d6fc1

import Mathlib.Tactic

theorem solution (m t : Int) :
    let a := 2 * m + t
    let c2_mu := m * (m - 1) + m * (m - 3) + t * (t - 5)
    let c2_lam := m * (m - 1) + m * (m - 3) + m * (m - 5) + m * (m - 7) + (2 * t) * (2 * t - 9)
    2 * c2_mu - c2_lam = 2 * (2 * a + t * (2 - t)) := by
  intro a c2_mu c2_lam
  simp only [a, c2_mu, c2_lam]
  ring
