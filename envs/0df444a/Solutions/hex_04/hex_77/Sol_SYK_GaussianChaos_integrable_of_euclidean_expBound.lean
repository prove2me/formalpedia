-- Prove2me | solution 1 for SYK.GaussianChaos.integrable_of_euclidean_expBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:59:38.875116+00:00
-- url     : https://prove2.me/submissions/b61fee30-16fe-4000-88ef-d0522396527e

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_1b.hex_7d.Thm_SYK_GaussianConcentration_integrable_exp_c_sum_abs_pi

section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
/-- The bound for the Euclidean norm used for the disorder vector
in the manuscript. -/
private theorem euclidean_norm_le_sum_abs (g : ι → ℝ) :
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ ≤ ∑ j, |g j| := by
  classical
  have hsum : (WithLp.toLp 2 g : EuclideanSpace ℝ ι) =
      ∑ j, EuclideanSpace.single j (g j) := by
    ext i
    simp
  calc
    ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ =
        ‖∑ j, EuclideanSpace.single j (g j)‖ := congrArg norm hsum
    _ ≤ ∑ j, ‖EuclideanSpace.single j (g j)‖ := norm_sum_le _ _
    _ = ∑ j, |g j| := by simp
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution
    (h : (ι → ℝ) → ℝ) (hh : Continuous h)
    (C c : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hb : ∀ g, |h g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    Integrable h (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hbase : Integrable (fun g : ι → ℝ => C * Real.exp (c * ∑ j, |g j|))
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (SYK.GaussianConcentration.integrable_exp_c_sum_abs_pi c).const_mul C
  apply hbase.mono' hh.aestronglyMeasurable
  filter_upwards [] with g
  rw [Real.norm_eq_abs]
  exact (hb g).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (euclidean_norm_le_sum_abs g) hc)) hC)
end SYK.GaussianChaos
