-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm10_sinh_sq_rad_cross
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:38:21.851604+00:00
-- url     : https://prove2.me/submissions/4122218f-100f-4fd0-8077-cbac7dae2fac

theorem solution (N : Int) :
    (2 * N - (N + 2)) * (2 * N - (N + 2)) = (N - 2) * (N - 2) /\
    4 * (2 * N) * (N + 2) = 8 * N * (N + 2) := by
  refine ⟨by grind, by grind⟩
