-- Prove2me | solution 1 for BkmEntropicCurvature.thm21_global_bloch_Om2_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:22:18.234961+00:00
-- url     : https://prove2.me/submissions/7d451371-a0d8-4b1c-801e-40aacaa20e1b

theorem solution (ry rz ar : Int) :
    (-4 * ry * (ar * ry) + (-4 * rz) * (ar * rz)) + 4 * (ry * ry + rz * rz) * ar = 0 := by
  grind
