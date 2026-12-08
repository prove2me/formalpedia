-- Prove2me | solution 1 for YM156Certs.thm21_parity_np_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:59:37.817242+00:00
-- url     : https://prove2.me/submissions/a6967a8c-43db-46f3-a63d-f8da4d05a3b4

theorem solution :
    Nat.beq (4 * 1) 4 = true ∧
    Nat.blt 1 8 = true ∧
    Nat.beq (2 * 4) 8 = true := by
  exact ⟨rfl, rfl, rfl⟩
