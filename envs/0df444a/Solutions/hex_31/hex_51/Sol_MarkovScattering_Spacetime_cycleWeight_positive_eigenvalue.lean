-- Prove2me | solution 1 for MarkovScattering.Spacetime.cycleWeight_positive_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:05:34.510929+00:00
-- url     : https://prove2.me/submissions/20b6c2a5-f84d-478a-a55d-1ef4420f282d

import Definitions.hex_ec.hex_8f.Def_MarkovScattering_BiasedCycle
open scoped BigOperators
open MarkovScattering.Spacetime

private theorem cycleWeight_row_sum (n : ℕ) [NeZero n] (η : ℝ) (x : ZMod n) :
    ∑ y : ZMod n, cycleWeight n η x y = cycleEnergy η := by
  classical
  simp [cycleWeight, cycleEnergy, Finset.sum_add_distrib]
private theorem cycleWeight_reverse (n : ℕ) (η : ℝ) (x y : ZMod n) :
    cycleWeight n (-η) x y = cycleWeight n η y x := by
  have hplus : (x = y + 1) = (y = x - 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  have hminus : (x = y - 1) = (y = x + 1) := by
    apply propext
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [cycleWeight, neg_neg, hplus, hminus, add_comm]

theorem solution (n : ℕ) [NeZero n] (η E : ℝ)
    (f : ZMod n → ℝ) (hf : ∀ x, 0 < f x)
    (heigen : ∀ x, ∑ y : ZMod n, cycleWeight n η x y * f y = E * f x) :
    E = cycleEnergy η := by
  classical
  have hcol (y : ZMod n) : ∑ x : ZMod n, cycleWeight n η x y = cycleEnergy η := by
    have he : cycleEnergy (-η) = cycleEnergy η := by simp [cycleEnergy, add_comm]
    simpa only [cycleWeight_reverse, he] using cycleWeight_row_sum n (-η) y
  have hsum : 0 < ∑ x : ZMod n, f x :=
    Finset.sum_pos (fun x _ => hf x) ⟨0, Finset.mem_univ _⟩
  apply mul_right_cancel₀ hsum.ne'
  calc
    E * (∑ x : ZMod n, f x) = ∑ x : ZMod n, ∑ y : ZMod n, cycleWeight n η x y * f y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => (heigen x).symm)
    _ = ∑ y : ZMod n, (∑ x : ZMod n, cycleWeight n η x y) * f y := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by simp only [hcol, Finset.mul_sum]
