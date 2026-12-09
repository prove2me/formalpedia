-- Prove2me | solution 1 for YM199.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:21:10.863025+00:00
-- url     : https://prove2.me/submissions/3954bd02-d2c3-4900-908c-de6beb1cd79f

theorem solution : (a b : Nat) -> a <= a + b
  | _, 0 => Nat.le.refl
  | a, Nat.succ b => Nat.le.step (solution a b)
