-- Prove2me | Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
-- name    : SLT_RMT_MatBern
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:36:22.44082+00:00
-- url     : https://prove2.me/theorems/dd6f35f0-fa6d-58f0-9f9b-cc586d5672fb
-- title:
--   Mat Bern
-- statement:
--   Definitions and structural lemmas for Mat Bern, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
namespace RMT
variable {Ω : Type*} [MeasurableSpace Ω]
local instance _p2m_local_instance_f6f5cde0eb_71 {n : ℕ} : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
local instance _p2m_local_instance_f6f5cde0eb_72 {n : ℕ} : BorelSpace (Matrix (Fin n) (Fin n) ℝ) := ⟨rfl⟩
def MatrixBernsteinIndependent {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (μ : Measure Ω) : Prop :=
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) ℝ) := borel _
  @iIndepFun Ω (Fin N) _ (fun _ : Fin N => Matrix (Fin n) (Fin n) ℝ)
    (fun _ => inferInstance) X μ
def matrixBernsteinSum {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin N, X i ω
def matrixBernsteinPiFamily {n N : ℕ} :
    Fin N →
      (Fin N → Matrix (Fin n) (Fin n) ℝ) →
        Matrix (Fin n) (Fin n) ℝ :=
  fun i p => p i
@[simp]
lemma matrixBernsteinPiFamily_apply {n N : ℕ}
    (i : Fin N) (p : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    matrixBernsteinPiFamily i p = p i := rfl
def matrixBernsteinTraceMgf {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (l : ℝ) : ℝ :=
  ∫ ω, Matrix.trace (NormedSpace.exp (l • matrixBernsteinSum X ω)) ∂μ
def matrixBernsteinIndividualMgf {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (l : ℝ) (i : Fin N) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∫ ω, NormedSpace.exp (l • X i ω) ∂μ
def matrixBernsteinLogMgfSum {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (l : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin N, CFC.log (matrixBernsteinIndividualMgf μ X l i)
def matrixLargestEigenvalue {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hA : A.IsHermitian then
    hA.eigenvaluesToEuclideanLin ⟨0, by simpa using hn⟩
  else 0
def matrixBernsteinUpperTailEvent {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Set Ω :=
  {ω | matrixLargestEigenvalue hn (matrixBernsteinSum X ω) ≥ t}
def matrixBernsteinLowerTailEvent {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Set Ω :=
  {ω | matrixLargestEigenvalue hn (-(matrixBernsteinSum X ω)) ≥ t}
omit [MeasurableSpace Ω] in
@[simp]
lemma matrixBernsteinLowerTailEvent_eq_upperTailEvent_neg {n N : ℕ} (hn : 0 < n)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    matrixBernsteinLowerTailEvent hn X t =
      matrixBernsteinUpperTailEvent hn (fun i ω => -X i ω) t := by
  ext ω
  simp [matrixBernsteinLowerTailEvent, matrixBernsteinUpperTailEvent, matrixBernsteinSum]
def matrixBernsteinVarianceMatrix {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin N, ∫ ω, (X i ω) ^ 2 ∂μ
def matrixBernsteinVarianceProxy {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖matrixBernsteinVarianceMatrix μ X‖
omit [MeasurableSpace Ω] in
@[simp]
lemma matrixBernsteinSum_neg {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (ω : Ω) :
    matrixBernsteinSum (fun i ω => -X i ω) ω = -matrixBernsteinSum X ω := by
  simp [matrixBernsteinSum]
@[simp]
lemma matrixBernsteinVarianceMatrix_neg {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) :
    matrixBernsteinVarianceMatrix μ (fun i ω => -X i ω) =
      matrixBernsteinVarianceMatrix μ X := by
  simp [matrixBernsteinVarianceMatrix]
@[simp]
lemma matrixBernsteinVarianceProxy_neg {n N : ℕ} (μ : Measure Ω)
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) :
    matrixBernsteinVarianceProxy μ (fun i ω => -X i ω) =
      matrixBernsteinVarianceProxy μ X := by
  simp [matrixBernsteinVarianceProxy, matrixBernsteinVarianceMatrix]
def matrixBernsteinTailBound (n : ℕ) (σ_sq K t : ℝ) : ℝ :=
  2 * (n : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + K * t / 3))
def matrixBernsteinOneSidedTailBound (n : ℕ) (σ_sq K t : ℝ) : ℝ :=
  (n : ℝ) * Real.exp (-(t ^ 2 / 2) / (σ_sq + K * t / 3))
def matrixBernsteinMgfRate (K l : ℝ) : ℝ :=
  (l ^ 2 / 2) / (1 - |l| * K / 3)
def matrixBernsteinOptimizingLambda (σ_sq K t : ℝ) : ℝ :=
  t / (σ_sq + K * t / 3)
def matrixBernsteinNormEventAESubsetUpperLower {n N : ℕ} (μ : Measure Ω)
    (hn : 0 < n) (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∀ᵐ ω ∂μ,
      ω ∈ {ω | ‖matrixBernsteinSum X ω‖ ≥ t} →
        ω ∈ matrixBernsteinUpperTailEvent hn X t ∪ matrixBernsteinLowerTailEvent hn X t
def matrix_bernstein_inequality_hdp {n N : ℕ}
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℝ) : Prop :=
  0 < n →
    MatrixBernsteinIndependent X μ →
      (∀ i, Integrable (X i) μ) →
        (∀ i, Integrable (fun ω => (X i ω) ^ 2) μ) →
          (∀ i, ∫ ω, X i ω ∂μ = 0) →
            (∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) →
              (∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) →
                ∀ t : ℝ, 0 ≤ t →
                  (μ {ω | ‖matrixBernsteinSum X ω‖ ≥ t}).toReal ≤
                    matrixBernsteinTailBound n (matrixBernsteinVarianceProxy μ X) K t
end RMT


