-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm05_bohr_ceiling_strictly_beats_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:38:12.253502+00:00
-- url     : https://prove2.me/submissions/244285d1-bcb8-48e8-8f4c-da5ae265984a

theorem solution (N : Int) (hN : 3 <= N) :
    N * (N - 1) < N * N - 2 := by
  have h : N * N - 2 - N * (N - 1) = N - 2 := by grind
  omega
