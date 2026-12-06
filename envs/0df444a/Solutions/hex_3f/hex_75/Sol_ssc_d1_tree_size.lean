-- Prove2me | solution 1 for ssc_d1_tree_size
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:48.624513+00:00
-- url     : https://prove2.me/submissions/fa5d6a36-7fca-46e1-af8b-214654f240ae

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring


theorem solution (B X ρ : ℝ) (hB : 1 ≤ B) (hX : 0 ≤ X) (hρ : 0 ≤ ρ) (small : ρ < 1)
    (width : ℕ → ℕ) (root : width 0 = 1)
    (branches : ∀ d, (width (d+1):ℝ) ≤ (width d:ℝ)*B*Real.exp (X*ρ^d)) (depth : ℕ) :
    (((Finset.range (depth+1)).sum width : ℕ) : ℝ) ≤
      ((depth:ℝ)+1) * B^depth * Real.exp (X/(1-ρ)) := by
  have levels (d : ℕ) : (width d:ℝ) ≤
      B^d * Real.exp (X*(Finset.range d).sum (fun j => ρ^j)) := by
    induction d with
    | zero => simp [root]
    | succ d ih =>
      refine (branches d).trans ?_
      calc
        _ ≤ (B^d * Real.exp (X*(Finset.range d).sum (fun j => ρ^j))) *
            B * Real.exp (X*ρ^d) := by gcongr
        _ = _ := by
          rw [Finset.sum_range_succ, mul_add, Real.exp_add, pow_succ]
          ring
  have limited (d : ℕ) : (Finset.range d).sum (fun j => ρ^j) ≤ (1-ρ)⁻¹ :=
    sum_le_hasSum _ (fun j _ => pow_nonneg hρ j) (hasSum_geometric_of_lt_one hρ small)
  push_cast
  calc
    _ ≤ (Finset.range (depth+1)).sum (fun _ => B^depth * Real.exp (X/(1-ρ))) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (levels j).trans (mul_le_mul
        (pow_le_pow_right₀ hB (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
        (Real.exp_le_exp.mpr (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (limited j) hX))
        (Real.exp_pos _).le (pow_nonneg (by linarith) _))
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]
