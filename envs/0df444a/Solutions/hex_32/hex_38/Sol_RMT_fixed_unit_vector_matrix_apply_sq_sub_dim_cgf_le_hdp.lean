-- Prove2me | solution 1 for RMT.fixed_unit_vector_matrix_apply_sq_sub_dim_cgf_le_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:11.403589+00:00
-- url     : https://prove2.me/submissions/e96c611c-4be8-45e0-b314-c242c8dcb792

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_8d.hex_60.Thm_RMT_row_inner_hasSubgaussianMGF_of_max_row_psi2
import Theorems.hex_47.hex_cc.Thm_RMT_frobeniusNorm_one_sq
import Theorems.hex_f2.hex_67.Thm_RMT_operatorNorm_one_pos_of_pos
import Theorems.hex_30.hex_44.Thm_RMT_operatorNorm_one_eq_of_pos
import Theorems.hex_33.hex_76.Thm_RMT_hdpHansonWrightConstant_pos
import Theorems.hex_82.hex_1f.Thm_RMT_hdpHansonWrightConstant_domain
import Theorems.hex_3b.hex_7e.Thm_RMT_hdpHansonWrightConstant_diag_quad
import Theorems.hex_15.hex_21.Thm_RMT_hdpHansonWrightConstant_offdiag_domain
import Theorems.hex_ba.hex_af.Thm_RMT_hdpHansonWrightConstant_offdiag_quad
import Theorems.hex_a6.hex_44.Thm_RMT_randomVector_rowProjection_eq_toEuclideanLin
import Theorems.hex_cb.hex_4b.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_row_projection_iIndepFun
import Theorems.hex_50.hex_b7.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_row_projection_second_moment_one
import Theorems.hex_5c.hex_b5.Thm_RMT_centeredQuadraticForm_one_eq_norm_sq_sub_nat
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_40.hex_fb.Thm_HansonWright_hasHansonWrightMGF_of_subgaussian
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul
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
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K l : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hl : |l| ≤ (2 * hdpHansonWrightConstant * K ^ 2)⁻¹)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    cgf (fun ω => ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ)) μ l ≤
      hdpHansonWrightConstant * l ^ 2 * K ^ 4 * (m : ℝ) := by
  let X : Fin m → Ω → ℝ :=
    fun i => fun ω => inner ℝ (randomMatrixRowVector A i ω) x
  have h_indep : iIndepFun X μ := by
    dsimp [X]
    exact hA.row_projection_iIndepFun x
  have hX_subG :
      ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ := by
    intro i
    dsimp [X]
    exact row_inner_hasSubgaussianMGF_of_max_row_psi2
      (A := A) (μ := μ) hK_def hA.finite_row_psi2 i hx
  have hHW : HansonWright.HasHansonWrightMGF μ (1 : Matrix (Fin m) (Fin m) ℝ)
      X K hdpHansonWrightConstant :=
    HansonWright.hasHansonWrightMGF_of_subgaussian
      hK hdpHansonWrightConstant_pos hdpHansonWrightConstant_domain
      hdpHansonWrightConstant_diag_quad hdpHansonWrightConstant_offdiag_domain
      hdpHansonWrightConstant_offdiag_quad (operatorNorm_one_pos_of_pos hm) h_indep hX_subG
  have hX_sq_int : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := by
    intro i
    exact integrable_pow_of_integrable_exp_mul
      (X := X i) (t := 1) one_ne_zero
      (by simpa using (hX_subG i).integrable_exp_mul 1)
      (by simpa using (hX_subG i).integrable_exp_mul (-1)) 2
  have hsecond : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1 := by
    intro i
    dsimp [X]
    exact hA.row_projection_second_moment_one i hx
  have hcenter_eq : ∀ ω,
      HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin m) (Fin m) ℝ) X ω =
        ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ) := by
    intro ω
    calc
      HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin m) (Fin m) ℝ) X ω
          = ‖HansonWright.randomVector X ω‖ ^ 2 - (m : ℝ) := by
              exact centeredQuadraticForm_one_eq_norm_sq_sub_nat hX_sq_int hsecond ω
      _ = ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ) := by
              rw [show HansonWright.randomVector X ω =
                (randomMatrix A ω).toEuclideanLin x by
                  dsimp [X]
                  exact randomVector_rowProjection_eq_toEuclideanLin A ω x]
  have hdomain :
      |l| ≤ (2 * hdpHansonWrightConstant * K ^ 2 *
          HansonWright.operatorNorm (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ := by
    simpa [operatorNorm_one_eq_of_pos hm, mul_assoc] using hl
  have hcgf := hHW.1 l hdomain
  have hfun :
      (fun ω => ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ)) =
        HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin m) (Fin m) ℝ) X := by
    funext ω
    exact (hcenter_eq ω).symm
  calc
    cgf (fun ω => ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - (m : ℝ)) μ l
        = cgf (HansonWright.centeredQuadraticForm μ
            (1 : Matrix (Fin m) (Fin m) ℝ) X) μ l := by rw [hfun]
    _ ≤ hdpHansonWrightConstant * l ^ 2 * K ^ 4 *
        HansonWright.frobeniusNorm (1 : Matrix (Fin m) (Fin m) ℝ) ^ 2 := hcgf
    _ = hdpHansonWrightConstant * l ^ 2 * K ^ 4 * (m : ℝ) := by
        rw [frobeniusNorm_one_sq (n := m)]
end RMT
