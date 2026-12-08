-- Prove2me | solution 1 for YM170.thm31_watson_bessel_core
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:16:54.134718+00:00
-- url     : https://prove2.me/submissions/68a1c59d-f04f-497f-915a-19282d0bbe7e

set_option autoImplicit false

theorem solution :
    Nat.beq (24 * (2 * 0 + 3)) ((0 + 2) * (0 + 3) * (0 + 3) * (0 + 4)) = true ∧
    Nat.beq (2 * (24 * (2 * 1 + 3))) ((1 + 2) * (1 + 3) * (1 + 3) * (1 + 4)) = true ∧
    Nat.beq (1 + 2) 3 = true ∧
    Nat.beq (3 * 16) 48 = true ∧
    Nat.beq (16 * 48) 768 = true ∧
    Nat.beq (15 * 768) 11520 = true := by decide
