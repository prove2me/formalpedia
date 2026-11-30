-- Prove2me | solution 1 for HansonWright.sum_powerset_cut_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:37.138118+00:00
-- url     : https://prove2.me/submissions/d0f76d11-1f2c-4a79-9093-da12906c0d3a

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
theorem _root_.solution {n : ℕ} (i j : Fin n) (a : ℝ) :
    (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      (if i ∈ s ∧ j ∉ s then a else 0)) =
      (((Finset.univ : Finset (Fin n)).powerset.filter
        (fun s => i ∈ s ∧ j ∉ s)).card : ℝ) * a := by
  classical
  rw [← Finset.sum_filter]
  simp
end HansonWright
