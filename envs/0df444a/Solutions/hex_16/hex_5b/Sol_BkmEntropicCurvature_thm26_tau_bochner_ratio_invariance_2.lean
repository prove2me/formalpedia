-- Prove2me | solution 2 for BkmEntropicCurvature.thm26_tau_bochner_ratio_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:23:36.192808+00:00
-- url     : https://prove2.me/submissions/ef1c4772-2632-419f-b658-7d075961ed7c

theorem solution (r tau : Int) (hr : r >= 2) (htau : tau > 0) :
    (r * (-1) + r = 0) /\ (r * 1 + r * r = r * (r + 1)) /\ (r * (r + 1) >= 6) /\ (2 * tau > 0) := by
  have hr1 : r + 1 >= 3 := by omega
  have hprod : r * (r + 1) >= 2 * 3 := Int.mul_le_mul hr hr1 (by omega) (by omega)
  refine ⟨by grind, by grind, by omega, by omega⟩
