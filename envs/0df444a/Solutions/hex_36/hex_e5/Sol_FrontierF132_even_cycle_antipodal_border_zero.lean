-- Prove2me | solution 1 for FrontierF132.even_cycle_antipodal_border_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:57:34.013588+00:00
-- url     : https://prove2.me/submissions/55044d85-ea77-4d12-8d7b-f124d4951a15

theorem solution (k i : Nat) (h : i ≤ k) :
    i + (k - i) - k = 0 := by
  omega
