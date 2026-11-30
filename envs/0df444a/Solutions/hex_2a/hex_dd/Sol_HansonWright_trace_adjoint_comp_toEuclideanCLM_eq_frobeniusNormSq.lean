-- Prove2me | solution 1 for HansonWright.trace_adjoint_comp_toEuclideanCLM_eq_frobeniusNormSq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:40:15.240328+00:00
-- url     : https://prove2.me/submissions/bebac4f2-81e5-4424-aa35-bce5e5fcc685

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
import Theorems.hex_ef.hex_6f.Thm_HansonWright_toEuclideanCLM_adjoint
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
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)))
      ((ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap) = frobeniusNormSq A := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.adjoint T ∘L T
  change (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))) S.toLinearMap = frobeniusNormSq A
  rw [LinearMap.trace_eq_sum_inner S.toLinearMap (EuclideanSpace.basisFun (Fin n) ℝ)]
  unfold frobeniusNormSq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [S, T]
  rw [EuclideanSpace.basisFun_apply]
  rw [Matrix.toEuclideanCLM_toLp]
  rw [toEuclideanCLM_adjoint]
  rw [Matrix.toEuclideanCLM_toLp]
  rw [PiLp.inner_apply]
  simp only [PiLp.single_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.mulVec,
    dotProduct]
  rw [Finset.sum_eq_single j]
  · simp
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro i _ hij
    simp [hij]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim
end HansonWright
