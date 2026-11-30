-- Prove2me | solution 1 for GaussianSobolev.smoothCutoff_deriv_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:11:24.244678+00:00
-- url     : https://prove2.me/submissions/32dda74c-4469-410d-bdbc-b83049bef0ce

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Theorems.hex_c4.hex_88.Thm_GaussianSobolev_smoothCutoff_contDiff
import Theorems.hex_0f.hex_cc.Thm_GaussianSobolev_smoothCutoff_eq_zero_of_ge


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖deriv smoothCutoff x‖ ≤ C := by
  -- smoothCutoff is smooth with compact support, so its derivative is bounded
  have hsmooth := smoothCutoff_contDiff
  -- The derivative is continuous (smoothCutoff is C^∞)
  have hcont : Continuous (deriv smoothCutoff) :=
    hsmooth.continuous_deriv (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  -- The derivative has compact support (support ⊆ [-2, 2] since smoothCutoff is constant outside)
  have hsupp : HasCompactSupport (deriv smoothCutoff) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-2) 2) isCompact_Icc
    intro x hx
    rw [Function.mem_support] at hx
    -- x must be in [-2, 2], otherwise deriv = 0
    simp only [Set.mem_Icc]
    constructor <;> by_contra habs <;> push Not at habs
    · -- Case: x < -2, show deriv = 0 (contradiction with hx)
      have heq : ∀ᶠ y in nhds x, smoothCutoff y = 0 := by
        have hradius : 0 < -x - 2 := by linarith
        refine Metric.eventually_nhds_iff.mpr ⟨-x - 2, hradius, ?_⟩
        intro y hy
        apply smoothCutoff_eq_zero_of_ge
        rw [Real.dist_eq] at hy
        -- x < -2, |y - x| < -x - 2 implies y < -2, hence |y| > 2
        have habs := abs_lt.mp hy
        linarith [abs_of_neg (show y < 0 by linarith)]
      exact hx (HasDerivAt.deriv ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq))
    · -- Case: x > 2, show deriv = 0 (contradiction with hx)
      have heq : ∀ᶠ y in nhds x, smoothCutoff y = 0 := by
        have hradius : 0 < x - 2 := by linarith
        refine Metric.eventually_nhds_iff.mpr ⟨x - 2, hradius, ?_⟩
        intro y hy
        apply smoothCutoff_eq_zero_of_ge
        rw [Real.dist_eq] at hy
        -- x > 2, |y - x| < x - 2 implies y > 2, hence |y| > 2
        have habs := abs_lt.mp hy
        linarith [abs_of_pos (show y > 0 by linarith)]
      exact hx (HasDerivAt.deriv ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq))
  -- Continuous function with compact support is bounded
  have ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  use max C 1
  constructor
  · exact lt_max_of_lt_right one_pos
  · intro x
    calc ‖deriv smoothCutoff x‖ ≤ C := hC x
      _ ≤ max C 1 := le_max_left C 1
end GaussianSobolev
