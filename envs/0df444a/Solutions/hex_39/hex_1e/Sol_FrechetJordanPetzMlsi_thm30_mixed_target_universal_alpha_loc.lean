-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm30_mixed_target_universal_alpha_loc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:43:00.971872+00:00
-- url     : https://prove2.me/submissions/a2b12c00-02b5-421b-a0ac-dd7b2e7509f7

theorem solution (N eta_n eta_d : Int)
    (hN : N >= 3) (hhi : eta_n <= eta_d) :
    4 * N * eta_d - 2 * N * eta_n = 2 * N * (2 * eta_d - eta_n) /\
    (2 * eta_d - eta_n >= eta_d) /\ (2 * N > 0) := by
  refine ⟨by grind, by omega, by omega⟩
