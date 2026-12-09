-- Prove2me | solution 1 for Airr_9MBSZ3.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:00:28.587161+00:00
-- url     : https://prove2.me/submissions/f16fef1f-258e-40b8-9728-037bacc2fc71

theorem solution (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (solution a b)
