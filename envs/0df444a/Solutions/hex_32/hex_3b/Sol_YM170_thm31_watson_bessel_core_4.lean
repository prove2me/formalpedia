-- Prove2me | solution 4 for YM170.thm31_watson_bessel_core
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:29.14904+00:00
-- url     : https://prove2.me/submissions/3336f6f3-6cda-4526-9b9e-5df142bbfaf6


set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    Nat.beq (24 * (2 * 0 + 3)) ((0 + 2) * (0 + 3) * (0 + 3) * (0 + 4)) = true ∧
    Nat.beq (2 * (24 * (2 * 1 + 3))) ((1 + 2) * (1 + 3) * (1 + 3) * (1 + 4)) = true ∧
    Nat.beq (1 + 2) 3 = true ∧
    Nat.beq (3 * 16) 48 = true ∧
    Nat.beq (16 * 48) 768 = true ∧
    Nat.beq (15 * 768) 11520 = true := by
  first | rfl | decide
