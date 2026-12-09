-- Prove2me | solution 1 for Airr_8XVA1F.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:40:42.443044+00:00
-- url     : https://prove2.me/submissions/6cdc8253-e76f-4f61-aca8-2464b804d9ba

theorem solution (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (solution a b)
