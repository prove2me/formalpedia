-- Prove2me | solution 1 for YM170.thm41_b16_q4_krawtchouk_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:02:27.195848+00:00
-- url     : https://prove2.me/submissions/a53336ac-9988-4c7d-b1f9-35c9191d4f52

theorem solution :
    Nat.beq (1 + 12 + 12 + 16) 41 = true ∧
    Nat.beq (4 * 3 + 6 * 2 + 4 * 1 + 1 * 1) 29 = true ∧
    Nat.beq (29 + 4 * 3) (7 * 3 + 4 * 5) = true ∧
    Nat.beq (29 * 29 + 4 * 9 + 7 * 9 + 4 * 25) 1040 = true ∧
    Nat.beq (6 * 5 + 6 * 3 + 2 * 2) 52 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
