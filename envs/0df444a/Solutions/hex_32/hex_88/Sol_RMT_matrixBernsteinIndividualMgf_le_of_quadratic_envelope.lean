-- Prove2me | solution 1 for RMT.matrixBernsteinIndividualMgf_le_of_quadratic_envelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:52.532247+00:00
-- url     : https://prove2.me/submissions/4f0248d1-4933-4936-85ee-f91e75e81dfc

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_92.hex_c4.Thm_RMT_integral_matrix_le_of_ae_le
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
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {l g : ℝ}
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (h_envelope :
      ∀ᵐ ω ∂μ,
        NormedSpace.exp (l • X i ω) ≤
          1 + l • X i ω + g • (X i ω) ^ 2)
    (hone_add_le_exp :
      1 + g • (∫ ω, (X i ω) ^ 2 ∂μ) ≤
        NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ)) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  let Q : Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun ω => 1 + l • X i ω + g • (X i ω) ^ 2
  have hQ_int : Integrable Q μ := by
    exact ((integrable_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))).add
      (h_X_int.smul l)).add (h_X2_int.smul g)
  have hintegral_le :
      (∫ ω, NormedSpace.exp (l • X i ω) ∂μ) ≤ ∫ ω, Q ω ∂μ :=
    integral_matrix_le_of_ae_le h_exp_int hQ_int
      (by simpa [Q] using h_envelope)
  have hQ_integral :
      (∫ ω, Q ω ∂μ) = 1 + g • ∫ ω, (X i ω) ^ 2 ∂μ := by
    calc
      (∫ ω, Q ω ∂μ)
          = ∫ ω, (1 : Matrix (Fin n) (Fin n) ℝ) + l • X i ω +
              g • (X i ω) ^ 2 ∂μ := by
            rfl
      _ = (∫ ω, (1 : Matrix (Fin n) (Fin n) ℝ) + l • X i ω ∂μ) +
            ∫ ω, g • (X i ω) ^ 2 ∂μ := by
            simpa using
              (integral_add
                (μ := μ)
                (f := fun ω =>
                  (1 : Matrix (Fin n) (Fin n) ℝ) + l • X i ω)
                (g := fun ω => g • (X i ω) ^ 2)
                ((integrable_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))).add
                  (h_X_int.smul l)) (h_X2_int.smul g))
      _ = (∫ ω, (1 : Matrix (Fin n) (Fin n) ℝ) ∂μ) +
            ∫ ω, l • X i ω ∂μ + ∫ ω, g • (X i ω) ^ 2 ∂μ := by
            simpa [add_assoc] using
              congrArg (fun A => A + ∫ ω, g • (X i ω) ^ 2 ∂μ)
                (integral_add
                  (μ := μ)
                  (f := fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
                  (g := fun ω => l • X i ω)
                  (integrable_const (c := (1 : Matrix (Fin n) (Fin n) ℝ)))
                  (h_X_int.smul l))
      _ = 1 + l • (∫ ω, X i ω ∂μ) + g • ∫ ω, (X i ω) ^ 2 ∂μ := by
            rw [integral_const, probReal_univ, one_smul, integral_smul, integral_smul]
      _ = 1 + g • ∫ ω, (X i ω) ^ 2 ∂μ := by
            rw [h_mean_zero]
            simp
  calc
    matrixBernsteinIndividualMgf μ X l i =
        ∫ ω, NormedSpace.exp (l • X i ω) ∂μ := rfl
    _ ≤ ∫ ω, Q ω ∂μ := hintegral_le
    _ = 1 + g • ∫ ω, (X i ω) ^ 2 ∂μ := hQ_integral
    _ ≤ NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := hone_add_le_exp
end RMT
