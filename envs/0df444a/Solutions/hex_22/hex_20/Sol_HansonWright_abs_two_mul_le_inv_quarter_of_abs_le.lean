-- Prove2me | solution 1 for HansonWright.abs_two_mul_le_inv_quarter_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:06:38.589122+00:00
-- url     : https://prove2.me/submissions/d4724117-37f7-4d12-b12e-acd7b4ac20b4

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {a C l : ℝ}
    (ha : 0 < a) (hC : 0 < C)
    (hl : |l| ≤ (2 * C * a)⁻¹) :
    |2 * l| ≤ (2 * (C / 4) * a)⁻¹ := by
  have hbase : |2 * l| ≤ 2 * (2 * C * a)⁻¹ := by
    calc
      |2 * l| = 2 * |l| := by rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (2 * C * a)⁻¹ := mul_le_mul_of_nonneg_left hl (by norm_num)
  have hleft : 2 * (2 * C * a)⁻¹ = (C * a)⁻¹ := by
    field_simp [hC.ne', ha.ne']
  have hright : (2 * (C / 4) * a)⁻¹ = 2 * (C * a)⁻¹ := by
    field_simp [hC.ne', ha.ne']
    ring
  calc
    |2 * l| ≤ 2 * (2 * C * a)⁻¹ := hbase
    _ = (C * a)⁻¹ := hleft
    _ ≤ 2 * (C * a)⁻¹ := by
      exact le_mul_of_one_le_left (inv_nonneg.mpr (mul_nonneg hC.le ha.le)) (by norm_num)
    _ = (2 * (C / 4) * a)⁻¹ := hright.symm
end HansonWright
