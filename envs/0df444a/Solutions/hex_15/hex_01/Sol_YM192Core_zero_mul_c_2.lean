-- Prove2me | solution 2 for YM192Core.zero_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:40:21.934643+00:00
-- url     : https://prove2.me/submissions/3e747b91-b310-4589-953d-461aa4ee8e41

theorem solution : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => solution a
