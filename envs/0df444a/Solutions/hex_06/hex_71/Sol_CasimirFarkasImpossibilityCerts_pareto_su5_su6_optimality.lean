-- Prove2me | solution 1 for CasimirFarkasImpossibilityCerts.pareto_su5_su6_optimality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:08:27.902103+00:00
-- url     : https://prove2.me/submissions/2825935a-5436-4cd4-9cf9-185463c5d089

theorem solution :
    (Nat.blt (6 * 6 * 5) (25 * 25) = true) ∧
    (Nat.blt (6 * 6) (5 * 5 * 5) = true) ∧
    (27 * 1 - 2 * 1 = 25) ∧
    (28 - 3 = 25) ∧
    (81 - 56 = 25) ∧
    (Nat.blt 25 (2 * 16) = true) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
