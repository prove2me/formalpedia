-- Prove2me | solution 1 for YM228.zero_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:19:10.882279+00:00
-- url     : https://prove2.me/submissions/b76edd43-024a-4e78-b190-c7d7583f78ee

theorem solution : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => solution a
