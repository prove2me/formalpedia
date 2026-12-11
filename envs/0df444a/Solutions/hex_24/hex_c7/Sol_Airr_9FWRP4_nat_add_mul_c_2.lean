-- Prove2me | solution 2 for Airr_9FWRP4.nat_add_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:26:30.414456+00:00
-- url     : https://prove2.me/submissions/06ad8748-1ab7-4dfd-a76b-4e0498e0682b

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  exact Nat.add_mul a b c
