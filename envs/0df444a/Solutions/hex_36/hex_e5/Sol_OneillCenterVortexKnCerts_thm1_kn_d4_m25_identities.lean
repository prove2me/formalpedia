-- Prove2me | solution 1 for OneillCenterVortexKnCerts.thm1_kn_d4_m25_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:39:25.368809+00:00
-- url     : https://prove2.me/submissions/6032e9f7-c478-4cbf-8807-3e5614d856d2

theorem solution :
    Nat.beq (25 * 25 + 4 * 25 - 10) (143 * 5) = true ∧
    Nat.beq (25 * 25 + 4 * 25 + 6) 731 = true ∧
    Nat.beq (25 * 25 + 12 * 25 - 2) 923 = true ∧
    Nat.blt (11 * 5) (7 * 9) = true ∧
    Nat.blt (11 * 5) (7 * 8) = true ∧
    Nat.blt (25 * 5) (7 * 18) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
