-- Prove2me | solution 1 for Airr_8Y0B2W.lt_add_succ_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:25:32.874672+00:00
-- url     : https://prove2.me/submissions/ba034d51-83c7-49a5-ab84-a45dfd9335fb

theorem solution (a : Nat) : ∀ k : Nat, a < (a + k) + 1
  | 0 => Nat.le.refl
  | k + 1 => Nat.le.step (solution a k)
