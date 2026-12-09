-- Prove2me | solution 1 for DistanceLaplacianSNFCore.paley_odd_3q_minus_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:54:52.584426+00:00
-- url     : https://prove2.me/submissions/edfc574e-74ff-42e8-9db2-c94e2b46ef66

theorem solution (t : Nat) (ht : 1 <= t) :
    (3 * (4 * t + 1) - 6) % 2 = 1 := by
  omega
