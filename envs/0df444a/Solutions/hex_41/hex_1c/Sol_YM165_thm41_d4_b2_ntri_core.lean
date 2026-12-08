-- Prove2me | solution 1 for YM165.thm41_d4_b2_ntri_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:41:07.565536+00:00
-- url     : https://prove2.me/submissions/cda68079-b8fd-41e7-8324-60cb6431b7ea

theorem solution :
    Nat.beq (24 + 96) 120 = true ∧
    Nat.beq (96 * 5) (120 * 4) = true ∧
    Nat.beq (48 + 96 + 96 + 24) 264 = true ∧
    Nat.beq (96 + 2 * 96 + 4 * 24) 384 = true ∧
    Nat.beq (384 * 11) (264 * 16) = true ∧
    Nat.beq (264 - 48) 216 = true ∧
    Nat.beq (384 * 9) (216 * 16) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
