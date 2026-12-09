-- Prove2me | solution 1 for YM169.thm31_k4_2loop_duality_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:41:56.467142+00:00
-- url     : https://prove2.me/submissions/9a509337-13d0-4d63-ba40-7b61f50217e9

theorem solution :
    Nat.beq (5 * 2) (4 * 2 + 2) = true ∧
    Nat.beq (3 * 3 + 0) (1 * 3 + 2 * 3) = true ∧
    Nat.beq (15 * (48 - 32 + 3)) 285 = true ∧
    Nat.beq (15 * (32 - 9)) 345 = true ∧
    Nat.beq (2 * 285) (345 + 225) = true ∧
    Nat.beq (3 * 3 * 25 * 2 * 1) (2 * 225) = true :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))
