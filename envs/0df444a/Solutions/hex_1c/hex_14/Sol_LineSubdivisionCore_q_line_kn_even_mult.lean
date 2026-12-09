-- Prove2me | solution 1 for LineSubdivisionCore.q_line_kn_even_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:46:35.323556+00:00
-- url     : https://prove2.me/submissions/00e3dc80-362d-4c94-ad24-0fb8fc7be4e6

theorem solution (n m : Nat) (hn : 6 ≤ n) (hm : 2 * n ≤ m) :
    (n - 2) + 2 + (m - 2 * n + 1) + (n - 2) + 1 = m := by
  omega
