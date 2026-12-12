-- Prove2me | solution 2 for ChiralCurvatureRectification.mittag_leffler_jacobi_positivity_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:35:48.188214+00:00
-- url     : https://prove2.me/submissions/ee0537c6-e05f-4c1a-bfc1-f41b2728fbca

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (lam x : Int) (n : Nat) :
    ((n + 2) * (n + 1) > 0) ∧
    (hPoly lam 3 = lam * (lam ^ 2 + 2)) ∧
    (hPoly lam 5 = lam * (lam ^ 4 + 20 * lam ^ 2 + 24)) ∧
    (hPoly lam 7 = lam * (lam ^ 6 + 70 * lam ^ 4 + 784 * lam ^ 2 + 720)) ∧
    (hPoly lam 9 = lam * (lam ^ 8 + 168 * lam ^ 6 + 6384 * lam ^ 4 + 52352 * lam ^ 2 + 40320)) ∧
    (jPoly x 2 = x ^ 2 - 2) ∧
    (jPoly x 4 = x ^ 4 - 20 * x ^ 2 + 24) ∧
    (jPoly x 6 = x ^ 6 - 70 * x ^ 4 + 784 * x ^ 2 - 720) ∧
    (jPoly x 8 = x ^ 8 - 168 * x ^ 6 + 6384 * x ^ 4 - 52352 * x ^ 2 + 40320) := by
  refine ⟨Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hPoly]; grind
  · simp [hPoly]; grind
  · simp [hPoly]; grind
  · simp [hPoly]; grind
  · simp [jPoly]; grind
  · simp [jPoly]; grind
  · simp [jPoly]; grind
  · simp [jPoly]; grind
