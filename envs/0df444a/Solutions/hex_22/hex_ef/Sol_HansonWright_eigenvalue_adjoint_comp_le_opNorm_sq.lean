-- Prove2me | solution 1 for HansonWright.eigenvalue_adjoint_comp_le_opNorm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:36:56.511423+00:00
-- url     : https://prove2.me/submissions/0df45298-1af1-4427-a4ce-f78d3b5b8c5e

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
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →L[ℝ] E) (i : Fin (Module.finrank ℝ E)) :
    let S : E →L[ℝ] E := ContinuousLinearMap.adjoint T ∘L T
    let hSpos : S.toLinearMap.IsPositive :=
      (ContinuousLinearMap.isPositive_adjoint_comp_self T).toLinearMap
    hSpos.isSymmetric.eigenvalues rfl i ≤ ‖T‖ ^ 2 := by
  intro S hSpos
  let hsym := hSpos.isSymmetric
  let b := hsym.eigenvectorBasis (by rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let e := b i
  let lam := hsym.eigenvalues rfl i
  have heig : S.toLinearMap e = lam • e := by
    exact hsym.apply_eigenvectorBasis (by rfl : Module.finrank ℝ E = Module.finrank ℝ E) i
  have hinner : inner ℝ (S e) e = lam := by
    rw [show S e = S.toLinearMap e by rfl, heig]
    rw [inner_smul_left]
    rw [inner_self_eq_norm_sq_to_K]
    simp [e, b]
  have hnorm_sq : ‖T e‖ ^ 2 = inner ℝ (S e) e := by
    simpa [S] using ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T e
  have hnorm_le : ‖T e‖ ≤ ‖T‖ := by
    have h := T.le_opNorm e
    simpa [e, b, OrthonormalBasis.norm_eq_one] using h
  have hnorm_nonneg : 0 ≤ ‖T e‖ := norm_nonneg _
  have hop_nonneg : 0 ≤ ‖T‖ := norm_nonneg _
  calc
    lam = ‖T e‖ ^ 2 := by rw [← hinner, ← hnorm_sq]
    _ ≤ ‖T‖ ^ 2 := by nlinarith
end HansonWright
