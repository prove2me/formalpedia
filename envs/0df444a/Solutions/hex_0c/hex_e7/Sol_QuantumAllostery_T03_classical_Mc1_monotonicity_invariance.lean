-- Prove2me | solution 1 for QuantumAllostery.T03_classical_Mc1_monotonicity_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:13:52.022412+00:00
-- url     : https://prove2.me/submissions/d1f7af6e-53db-4fc1-870c-1c27297d6a98

theorem solution (a0 a1 b0 b1 c : Int) :
    a1 * (b0 + b1 * c) - b1 * (a0 + a1 * c) = a1 * b0 - a0 * b1 := by
  simp only [Int.mul_add]
  have h1 : a1 * (b1 * c) = b1 * (a1 * c) := by ac_rfl
  have h2 : b1 * a0 = a0 * b1 := by ac_rfl
  rw [h1, h2]
  omega
