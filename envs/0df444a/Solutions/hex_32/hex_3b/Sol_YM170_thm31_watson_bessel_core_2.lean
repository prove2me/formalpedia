-- Prove2me | solution 2 for YM170.thm31_watson_bessel_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:00:58.770506+00:00
-- url     : https://prove2.me/submissions/d0625bcd-d719-46f2-8f84-1c3f06f4d1f5

theorem solution :
    Nat.beq (24 * (2 * 0 + 3)) ((0 + 2) * (0 + 3) * (0 + 3) * (0 + 4)) = true ∧
    Nat.beq (2 * (24 * (2 * 1 + 3))) ((1 + 2) * (1 + 3) * (1 + 3) * (1 + 4)) = true ∧
    Nat.beq (1 + 2) 3 = true ∧
    Nat.beq (3 * 16) 48 = true ∧
    Nat.beq (16 * 48) 768 = true ∧
    Nat.beq (15 * 768) 11520 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
