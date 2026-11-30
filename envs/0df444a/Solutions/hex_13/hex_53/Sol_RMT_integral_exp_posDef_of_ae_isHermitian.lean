-- Prove2me | solution 1 for RMT.integral_exp_posDef_of_ae_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:38:23.004622+00:00
-- url     : https://prove2.me/submissions/4840ae97-1b17-4a52-94bb-88c4bccafc72

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Theorems.hex_78.hex_f7.Thm_Matrix_exp_posDef_of_isHermitian
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


section
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
namespace RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
@[simp] private theorem matrixEntryLinearMap_apply (i j : n) (M : Matrix n n ℝ) :
    matrixEntryLinearMap i j M = M i j := rfl
variable [Fintype n]
private theorem matrixQuadraticFormLinearMap_apply (x : n → ℝ) (M : Matrix n n ℝ) :
    matrixQuadraticFormLinearMap x M = dotProduct (star x) (Matrix.mulVec M x) := by
  simp [matrixQuadraticFormLinearMap, dotProduct, Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change x i * x j * M i j = x i * (M i j * x j)
  ring
variable [DecidableEq n]
private theorem integral_exp_isHermitian_of_ae_isHermitian
    {μ : Measure Ω} {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (hZ_exp_int : Integrable (fun ω => exp (Z ω)) μ) :
    (∫ ω, exp (Z ω) ∂μ).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  have hentry : ∀ᵐ ω ∂μ,
      matrixEntryLinearMap j i (exp (Z ω)) = matrixEntryLinearMap i j (exp (Z ω)) := by
    filter_upwards [hZ_symm] with ω hZω
    have hExp : (exp (Z ω)).IsHermitian := Matrix.IsHermitian.exp hZω
    simpa using hExp.apply i j
  calc
    star ((∫ ω, exp (Z ω) ∂μ) j i) =
        matrixEntryLinearMap j i (∫ ω, exp (Z ω) ∂μ) := by
      simp
    _ = ∫ ω, matrixEntryLinearMap j i (exp (Z ω)) ∂μ := by
      exact (ContinuousLinearMap.integral_comp_comm (matrixEntryLinearMap j i) hZ_exp_int).symm
    _ = ∫ ω, matrixEntryLinearMap i j (exp (Z ω)) ∂μ := by
      exact integral_congr_ae hentry
    _ = matrixEntryLinearMap i j (∫ ω, exp (Z ω) ∂μ) := by
      exact ContinuousLinearMap.integral_comp_comm (matrixEntryLinearMap i j) hZ_exp_int
    _ = (∫ ω, exp (Z ω) ∂μ) i j := by
      simp
end RMT
end
end

set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]
variable [DecidableEq n]
namespace RMT
theorem _root_.solution
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (hZ_exp_int : Integrable (fun ω => exp (Z ω)) μ) :
    (∫ ω, exp (Z ω) ∂μ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (integral_exp_isHermitian_of_ae_isHermitian hZ_symm hZ_exp_int) ?_
  intro x hx
  let q : Ω → ℝ := fun ω => dotProduct (star x) (Matrix.mulVec (exp (Z ω)) x)
  have hq_int : Integrable q μ := by
    simpa [q, matrixQuadraticFormLinearMap_apply] using
      (matrixQuadraticFormLinearMap x).integrable_comp hZ_exp_int
  have hq_nonneg : 0 ≤ᵐ[μ] q := by
    filter_upwards [hZ_symm] with ω hZω
    exact (Matrix.exp_posDef_of_isHermitian hZω).posSemidef.dotProduct_mulVec_nonneg x
  have hq_pos_ae : ∀ᵐ ω ∂μ, 0 < q ω := by
    filter_upwards [hZ_symm] with ω hZω
    exact (Matrix.exp_posDef_of_isHermitian hZω).dotProduct_mulVec_pos hx
  have hsupport_pos : 0 < μ (Function.support q) := by
    have hsupport_ae : Set.univ ≤ᵐ[μ] Function.support q := by
      filter_upwards [hq_pos_ae] with ω hω _
      exact ne_of_gt hω
    have h_univ_le : μ Set.univ ≤ μ (Function.support q) := measure_mono_ae hsupport_ae
    have h_univ_pos : 0 < μ Set.univ := by
      simp
    exact h_univ_pos.trans_le h_univ_le
  have hq_integral_pos : 0 < ∫ ω, q ω ∂μ := by
    exact (integral_pos_iff_support_of_nonneg_ae hq_nonneg hq_int).2 hsupport_pos
  calc
    0 < ∫ ω, q ω ∂μ := hq_integral_pos
    _ = ∫ ω, matrixQuadraticFormLinearMap x (exp (Z ω)) ∂μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
        (matrixQuadraticFormLinearMap_apply x (exp (Z ω))).symm)
    _ = matrixQuadraticFormLinearMap x (∫ ω, exp (Z ω) ∂μ) := by
      exact ContinuousLinearMap.integral_comp_comm (matrixQuadraticFormLinearMap x) hZ_exp_int
    _ = dotProduct (star x) (Matrix.mulVec (∫ ω, exp (Z ω) ∂μ) x) := by
      rw [matrixQuadraticFormLinearMap_apply]
end RMT
