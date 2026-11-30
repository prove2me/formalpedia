-- Prove2me | solution 1 for PvsNP.stratified_miss_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:07:47.470615+00:00
-- url     : https://prove2.me/submissions/8735c02c-80f3-4ac3-b4b1-13cd251ab7e0

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-- Independent samples within strata miss all disagreements with probability
at most the exponential determined by the minimum sampling density. -/
theorem solution {Index : Type}
    (strata : Finset Index) (width misses : Index → ℝ)
    (draws : Index → ℕ) (density : ℝ)
    (positive : ∀ i ∈ strata, 0 < width i)
    (nonneg : ∀ i ∈ strata, 0 ≤ misses i)
    (bounded : ∀ i ∈ strata, misses i ≤ width i)
    (enough : ∀ i ∈ strata, density * width i ≤ (draws i : ℝ)) :
    (∏ i ∈ strata, (1 - misses i / width i) ^ draws i) ≤
      Real.exp (-density * ∑ i ∈ strata, misses i) := by
  have baseNonneg (i : Index) (hi : i ∈ strata) : 0 ≤ 1 - misses i / width i :=
    sub_nonneg.mpr ((div_le_iff₀ (positive i hi)).mpr (by simpa using bounded i hi))
  have localBound (i : Index) (hi : i ∈ strata) :
      (1 - misses i / width i) ^ draws i ≤ Real.exp (-density * misses i) := by
    have factor : 1 - misses i / width i ≤ Real.exp (-(misses i / width i)) := by
      simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(misses i / width i))
    have ratio : density ≤ (draws i : ℝ) / width i :=
      (le_div_iff₀ (positive i hi)).mpr (enough i hi)
    calc
      (1 - misses i / width i) ^ draws i ≤
          Real.exp (-(misses i / width i)) ^ draws i :=
        pow_le_pow_left₀ (baseNonneg i hi) factor _
      _ = Real.exp ((draws i : ℝ) * (-(misses i / width i))) := by
        rw [Real.exp_nat_mul]
      _ ≤ Real.exp (-density * misses i) := by
        apply Real.exp_le_exp.mpr
        have weighted := mul_le_mul_of_nonneg_right ratio (nonneg i hi)
        calc
          (draws i : ℝ) * (-(misses i / width i)) =
              -((draws i : ℝ) / width i * misses i) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
          _ ≤ -density * misses i := by
            linarith
  calc
    (∏ i ∈ strata, (1 - misses i / width i) ^ draws i) ≤
        ∏ i ∈ strata, Real.exp (-density * misses i) :=
      Finset.prod_le_prod (fun i hi => pow_nonneg (baseNonneg i hi) _) localBound
    _ = Real.exp (-density * ∑ i ∈ strata, misses i) := by
      rw [← Real.exp_sum, Finset.mul_sum]
