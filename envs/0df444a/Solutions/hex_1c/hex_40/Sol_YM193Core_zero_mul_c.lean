-- Prove2me | solution 1 for YM193Core.zero_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:49:58.754339+00:00
-- url     : https://prove2.me/submissions/84543c75-0d38-4ee8-b071-3c02850ca80e

theorem solution : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => solution a
