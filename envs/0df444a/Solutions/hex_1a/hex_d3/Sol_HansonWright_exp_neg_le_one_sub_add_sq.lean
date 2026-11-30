-- Prove2me | solution 1 for HansonWright.exp_neg_le_one_sub_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:27.217016+00:00
-- url     : https://prove2.me/submissions/15aa8b25-a874-4b3f-b7a9-63fcd5ed730f

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 := by
  have hden_pos : 0 < 1 + u := by linarith
  have hpoly_pos : 0 < 1 - u + u ^ 2 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h_exp_ge : 1 + u ≤ exp u := by
    simpa [add_comm] using Real.add_one_le_exp u
  have hinv : (exp u)⁻¹ ≤ (1 + u)⁻¹ :=
    (inv_le_inv₀ (exp_pos u) hden_pos).2 h_exp_ge
  have hrat : (1 + u)⁻¹ ≤ 1 - u + u ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hden_pos]
    ring_nf
    nlinarith [pow_nonneg hu 3]
  calc
    exp (-u) = (exp u)⁻¹ := by rw [exp_neg]
    _ ≤ (1 + u)⁻¹ := hinv
    _ ≤ 1 - u + u ^ 2 := hrat
end HansonWright
