-- Prove2me | solution 1 for RMT.matrixOperatorNorm_le_of_centered_quadratic_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:45.755469+00:00
-- url     : https://prove2.me/submissions/1845049b-31e6-41f9-8b01-224eee303d20

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_81.hex_e0.Thm_RMT_norm_le_one_of_mem_euclideanUnitBall
import Theorems.hex_3a.hex_a3.Thm_RMT_MatrixBilinearNet_exists_domain_near
import Theorems.hex_d3.hex_db.Thm_RMT_matrixOperatorNorm_le_of_forall_unit_abs_quadratic_le
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} {ε u : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA_symm : A.IsSymm)
    (N : CenteredMatrixBilinearNet n n ε) (hε_nonneg : 0 ≤ ε) (hε : 2 * ε < 1)
    (hu : 0 ≤ u)
    (hnet : ∀ x ∈ N.domainNet, |inner ℝ (A.toEuclideanLin x) x| ≤ u) :
    matrixOperatorNorm A ≤ u / (1 - 2 * ε) := by
  let M := matrixOperatorNorm A
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hden : 0 < 1 - 2 * ε := by linarith
  have hstep : M ≤ u + 2 * ε * M := by
    unfold M
    refine matrixOperatorNorm_le_of_forall_unit_abs_quadratic_le A hA_symm
      (add_nonneg hu (mul_nonneg (mul_nonneg (by norm_num) hε_nonneg) hM_nonneg)) ?_
    intro x hx
    have hx_sphere : x ∈ euclideanUnitSphere n := by
      simpa [euclideanUnitSphere, dist_eq_norm] using hx
    obtain ⟨x₀, hx₀_mem, hx₀_dist⟩ := N.toMatrixBilinearNet.exists_domain_near hx_sphere
    have hx₀_norm : ‖x₀‖ ≤ 1 :=
      norm_le_one_of_mem_euclideanUnitBall (N.domain_subset_unitBall hx₀_mem)
    have hAx₀x₀ : |inner ℝ (A.toEuclideanLin x₀) x₀| ≤ u :=
      hnet x₀ hx₀_mem
    have hA_dx : ‖A.toEuclideanLin (x - x₀)‖ ≤ M * ‖x - x₀‖ := by
      simpa [M, matrixOperatorNorm] using
        A.toEuclideanLin.toContinuousLinearMap.le_opNorm (x - x₀)
    have hA_x : ‖A.toEuclideanLin x‖ ≤ M * ‖x‖ := by
      simpa [M, matrixOperatorNorm] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x
    have hterm_x :
        |inner ℝ (A.toEuclideanLin (x - x₀)) x₀| ≤ M * ε := by
      calc
        |inner ℝ (A.toEuclideanLin (x - x₀)) x₀|
            ≤ ‖A.toEuclideanLin (x - x₀)‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (M * ‖x - x₀‖) * 1 := by
              exact mul_le_mul hA_dx hx₀_norm (norm_nonneg _)
                (mul_nonneg hM_nonneg (norm_nonneg _))
        _ = M * ‖x - x₀‖ := by ring
        _ ≤ M * ε := mul_le_mul_of_nonneg_left hx₀_dist hM_nonneg
    have hterm_y :
        |inner ℝ (A.toEuclideanLin x) (x - x₀)| ≤ M * ε := by
      calc
        |inner ℝ (A.toEuclideanLin x) (x - x₀)|
            ≤ ‖A.toEuclideanLin x‖ * ‖x - x₀‖ := abs_real_inner_le_norm _ _
        _ ≤ (M * ‖x‖) * ε := by
              exact mul_le_mul hA_x hx₀_dist (norm_nonneg _)
                (mul_nonneg hM_nonneg (norm_nonneg _))
        _ = M * ε := by rw [hx]; ring
    have hdecomp :
        inner ℝ (A.toEuclideanLin x) x =
          inner ℝ (A.toEuclideanLin x₀) x₀ +
            inner ℝ (A.toEuclideanLin (x - x₀)) x₀ +
              inner ℝ (A.toEuclideanLin x) (x - x₀) := by
      have hx_decomp : x₀ + (x - x₀) = x := by abel
      calc
        inner ℝ (A.toEuclideanLin x) x =
            inner ℝ (A.toEuclideanLin x) (x₀ + (x - x₀)) := by rw [hx_decomp]
        _ = inner ℝ (A.toEuclideanLin x) x₀ +
              inner ℝ (A.toEuclideanLin x) (x - x₀) := by rw [inner_add_right]
        _ = inner ℝ (A.toEuclideanLin (x₀ + (x - x₀))) x₀ +
              inner ℝ (A.toEuclideanLin x) (x - x₀) := by rw [hx_decomp]
        _ = inner ℝ (A.toEuclideanLin x₀ + A.toEuclideanLin (x - x₀)) x₀ +
              inner ℝ (A.toEuclideanLin x) (x - x₀) := by rw [map_add]
        _ = inner ℝ (A.toEuclideanLin x₀) x₀ +
              inner ℝ (A.toEuclideanLin (x - x₀)) x₀ +
                inner ℝ (A.toEuclideanLin x) (x - x₀) := by rw [inner_add_left]
    calc
      |inner ℝ (A.toEuclideanLin x) x|
          ≤ |inner ℝ (A.toEuclideanLin x₀) x₀| +
              |inner ℝ (A.toEuclideanLin (x - x₀)) x₀| +
                |inner ℝ (A.toEuclideanLin x) (x - x₀)| := by
            rw [hdecomp]
            have h₁ := abs_add_le
              (inner ℝ (A.toEuclideanLin x₀) x₀ +
                inner ℝ (A.toEuclideanLin (x - x₀)) x₀)
              (inner ℝ (A.toEuclideanLin x) (x - x₀))
            have h₂ := abs_add_le (inner ℝ (A.toEuclideanLin x₀) x₀)
              (inner ℝ (A.toEuclideanLin (x - x₀)) x₀)
            linarith
      _ ≤ u + M * ε + M * ε := by linarith
      _ = u + 2 * ε * M := by ring
  have hmul' : M * (1 - 2 * ε) ≤ u := by nlinarith
  exact (le_div_iff₀ hden).mpr (by simpa [M] using hmul')
end RMT
