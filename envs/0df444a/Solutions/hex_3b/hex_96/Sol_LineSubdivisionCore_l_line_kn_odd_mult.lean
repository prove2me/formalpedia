-- Prove2me | solution 1 for LineSubdivisionCore.l_line_kn_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:45:45.226161+00:00
-- url     : https://prove2.me/submissions/760ba891-9d55-4ebf-ba11-f50045d0adbe

theorem solution (n m : Nat) (hn : 5 ≤ n) (hm : 2 * n ≤ m) :
    (n - 1) + 1 + (m - 2 * n + 1) + (n - 2) + 1 = m := by
  omega
