-- Prove2me | solution 2 for JoinMultipartiteSNFCore.gen_wheel_odd_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:16:51.020504+00:00
-- url     : https://prove2.me/submissions/89e647fe-afa0-4074-8285-f837ab25c666

theorem solution (a m : Nat) (ha : a ≥ 1) (hm : m ≥ 3) :
    (a + m - 1) + 1 = a + m := by
  omega
