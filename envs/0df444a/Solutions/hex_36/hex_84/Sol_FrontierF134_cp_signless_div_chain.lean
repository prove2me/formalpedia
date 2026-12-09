-- Prove2me | solution 1 for FrontierF134.cp_signless_div_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:22:15.270457+00:00
-- url     : https://prove2.me/submissions/8f0ed243-2619-45d8-8257-6e3a4d418c6a

theorem solution (n : Nat) :
    (n - 1) ∣ (4 * (n - 1)) ∧
    (4 * (n - 1)) ∣ (4 * (n - 1) * (n - 2)) ∧
    (4 * (n - 1) * (n - 2)) ∣ (8 * (n - 1) * (n - 2)) := by
  refine ⟨⟨4, Nat.mul_comm (n - 1) 4 |>.symm⟩, ?_, ?_⟩
  · exact ⟨n - 2, rfl⟩
  · refine ⟨2, ?_⟩
    have h1 : 8 * (n - 1) * (n - 2) = 2 * (4 * (n - 1) * (n - 2)) := by
      have ha : 8 * (n - 1) = (2 * 4) * (n - 1) := by rfl
      rw [ha, Nat.mul_assoc 2 4 (n - 1), Nat.mul_assoc 2 (4 * (n - 1)) (n - 2)]
    rw [h1, Nat.mul_comm]
