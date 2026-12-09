-- Prove2me | solution 1 for YM169.thm21_3link_comm_gram_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:41:39.487721+00:00
-- url     : https://prove2.me/submissions/09bd9449-ba48-4fd5-bb2c-959ab3089622

theorem solution :
    Nat.beq (1 + 1 + 1) 3 = true ∧
    Nat.beq (2 * 2 + 2 * 2 + 1 * 1) 9 = true ∧
    Nat.beq (2 * 2 * 1) 4 = true ∧
    Nat.beq (24 / 12) 2 = true :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))
