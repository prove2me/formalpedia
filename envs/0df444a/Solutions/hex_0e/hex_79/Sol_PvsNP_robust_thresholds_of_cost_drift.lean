-- Prove2me | solution 1 for PvsNP.robust_thresholds_of_cost_drift
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:52:54.458905+00:00
-- url     : https://prove2.me/submissions/9ce4158f-d5ae-4dce-836e-7d98720769f9

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace PvsNP

/-- A large endpoint increase forces a large adjacent increase. The
intermediate sequence can rise and fall. -/
theorem exists_adjacent_cost_jump (center : ℕ → ℕ) (steps rise : ℕ)
    (positive : 0 < steps) (drift : center 0 + steps * rise ≤ center steps) :
    ∃ i < steps, center i + rise ≤ center (i + 1) := by
  by_contra! noJump
  have accumulation (j : ℕ) (within : j ≤ steps) :
      center j ≤ center 0 + j * rise := by
    induction j with
    | zero => simp
    | succ j ih =>
      have before : j < steps := by omega
      have bound := ih (Nat.le_of_lt before)
      have localBound := noJump j before
      rw [Nat.succ_mul]
      omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have bound := accumulation j (by omega)
  have localBound := noJump j (by omega)
  have upward : center 0 + (j * rise + rise) ≤ center (j + 1) := by
    simpa only [Nat.succ_mul] using drift
  omega

/-- A steep adjacent change in typical circuit sizes yields one budget
that accepts low-cost words and a higher comparator budget that stays
a prescribed Hamming distance from high-cost words. The patch bound
models the cost of changing fewer entries than the distance threshold. -/
theorem robust_thresholds_of_cost_drift_internal {Word : Type}
    (cost : Word → ℕ) (dist : Word → Word → ℕ) (center : ℕ → ℕ)
    (steps radius distance : ℕ) (positive : 0 < steps)
    (drift : center 0 + steps * (4 * radius + 1) ≤ center steps)
    (patch : ∀ x y, dist x y < distance → cost x ≤ cost y + radius) :
    ∃ i < steps, ∀ low high : Word,
      cost low ≤ center i + radius →
      center (i + 1) ≤ cost high + radius →
      cost low ≤ center i + radius ∧
        ∀ comparison : Word, cost comparison ≤ center i + 2 * radius →
          distance ≤ dist high comparison := by
  obtain ⟨i, before, jump⟩ := exists_adjacent_cost_jump center steps
    (4 * radius + 1) positive drift
  refine ⟨i, before, ?_⟩
  intro low high lowTypical highTypical
  refine ⟨lowTypical, ?_⟩
  intro comparison comparatorSmall
  by_contra! close
  have patched := patch high comparison close
  omega

end PvsNP

theorem solution {Word : Type}
    (cost : Word → ℕ) (dist : Word → Word → ℕ) (center : ℕ → ℕ)
    (steps radius distance : ℕ) (positive : 0 < steps)
    (drift : center 0 + steps * (4 * radius + 1) ≤ center steps)
    (patch : ∀ x y, dist x y < distance → cost x ≤ cost y + radius) :
    ∃ i < steps, ∀ low high : Word,
      cost low ≤ center i + radius →
      center (i + 1) ≤ cost high + radius →
      cost low ≤ center i + radius ∧
        ∀ comparison : Word, cost comparison ≤ center i + 2 * radius →
          distance ≤ dist high comparison := by
  exact PvsNP.robust_thresholds_of_cost_drift_internal cost dist center steps radius distance positive drift patch

#print axioms solution
