-- Prove2me | solution 1 for OneillCenterVortexKnCerts.thm4_k4_full_vs_rooted_and_d4_m25_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:40:06.142998+00:00
-- url     : https://prove2.me/submissions/7c21c98f-6f42-4644-b927-2ff54fa0a1fa

theorem solution :
    Nat.blt 11 19 = true ∧
    Nat.blt 19 31 = true ∧
    Nat.blt (143 * 5) 731 = true ∧
    Nat.blt 731 923 = true ∧
    Nat.beq (3 * 23) 69 = true ∧
    Nat.beq (3 * 253) 759 = true ∧
    Nat.beq (69 + 759) 828 = true ∧
    Nat.beq (3 * 276) 828 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
