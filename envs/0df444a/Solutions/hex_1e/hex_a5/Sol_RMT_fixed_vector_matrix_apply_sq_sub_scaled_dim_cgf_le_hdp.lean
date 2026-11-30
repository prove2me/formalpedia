-- Prove2me | solution 1 for RMT.fixed_vector_matrix_apply_sq_sub_scaled_dim_cgf_le_hdp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:46.557447+00:00
-- url     : https://prove2.me/submissions/475c566e-4d2f-4406-959d-d1ba5b8aea9e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_33.hex_76.Thm_RMT_hdpHansonWrightConstant_pos
import Theorems.hex_32.hex_38.Thm_RMT_fixed_unit_vector_matrix_apply_sq_sub_dim_cgf_le_hdp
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
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K l : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hK : 0 < K) (hl : |l| ≤ (m : ℝ) / (2 * hdpHansonWrightConstant * K ^ 2))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    cgf (fun ω => (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2)
        μ l ≤ hdpHansonWrightConstant * l ^ 2 * K ^ 4 / (m : ℝ) := by
  by_cases hx0 : x = 0
  · have hfun :
        (fun ω => (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2) =
          fun _ => (0 : ℝ) := by
      funext ω
      simp [hx0]
    rw [hfun]
    unfold cgf mgf
    simp
    unfold hdpHansonWrightConstant
    positivity
  · let r : ℝ := ‖x‖
    let y : EuclideanSpace ℝ (Fin n) := r⁻¹ • x
    let a : ℝ := r ^ 2 / (m : ℝ)
    let θ : ℝ := l * a
    have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
    have hr_pos : 0 < r := by
      dsimp [r]
      exact norm_pos_iff.mpr hx0
    have hr_nonneg : 0 ≤ r := hr_pos.le
    have ha_nonneg : 0 ≤ a := by
      dsimp [a]
      positivity
    have hr_sq_le_one : r ^ 2 ≤ 1 := by
      dsimp [r]
      nlinarith [norm_nonneg x, hx]
    have hy : ‖y‖ = 1 := by
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hx_eq : x = r • y := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hscaled_eq : ∀ ω,
        (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 =
          a * (‖(randomMatrix A ω).toEuclideanLin y‖ ^ 2 - (m : ℝ)) := by
      intro ω
      let T := (randomMatrix A ω).toEuclideanLin
      have hTx : T x = r • T y := by
        rw [hx_eq, map_smul]
      have hrnorm : ‖(r : ℝ)‖ = r := Real.norm_of_nonneg hr_nonneg
      dsimp [a]
      rw [hTx, norm_smul, hrnorm]
      change (m : ℝ)⁻¹ * (r * ‖T y‖) ^ 2 - r ^ 2 =
        r ^ 2 / (m : ℝ) * (‖T y‖ ^ 2 - (m : ℝ))
      field_simp [hmR_pos.ne']
    have hθ_domain : |θ| ≤ (2 * hdpHansonWrightConstant * K ^ 2)⁻¹ := by
      have ha_le : a ≤ (m : ℝ)⁻¹ := by
        dsimp [a]
        rw [div_eq_mul_inv]
        simpa [one_mul] using
          mul_le_mul_of_nonneg_right hr_sq_le_one (inv_nonneg.mpr hmR_pos.le)
      calc
        |θ| = |l| * a := by
          dsimp [θ]
          rw [abs_mul, abs_of_nonneg ha_nonneg]
        _ ≤ ((m : ℝ) / (2 * hdpHansonWrightConstant * K ^ 2)) * a :=
          mul_le_mul_of_nonneg_right hl ha_nonneg
        _ ≤ ((m : ℝ) / (2 * hdpHansonWrightConstant * K ^ 2)) * (m : ℝ)⁻¹ := by
          have hcoef_nonneg :
              0 ≤ (m : ℝ) / (2 * hdpHansonWrightConstant * K ^ 2) := by
            unfold hdpHansonWrightConstant
            positivity
          exact mul_le_mul_of_nonneg_left ha_le hcoef_nonneg
        _ = (2 * hdpHansonWrightConstant * K ^ 2)⁻¹ := by
          field_simp [hmR_pos.ne', hK.ne', hdpHansonWrightConstant_pos.ne']
    have hcgf_unit :=
      fixed_unit_vector_matrix_apply_sq_sub_dim_cgf_le_hdp
        (m := m) (n := n) hm (A := A) (μ := μ) hA hK_def hK hθ_domain hy
    have hcgf_eq :
        cgf (fun ω => (m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2)
            μ l =
          cgf (fun ω => ‖(randomMatrix A ω).toEuclideanLin y‖ ^ 2 - (m : ℝ)) μ θ := by
      unfold cgf mgf
      congr 1
      apply integral_congr_ae
      filter_upwards with ω
      congr 1
      rw [hscaled_eq ω]
      dsimp [θ]
      ring
    have hmain_le :
        hdpHansonWrightConstant * θ ^ 2 * K ^ 4 * (m : ℝ) ≤
          hdpHansonWrightConstant * l ^ 2 * K ^ 4 / (m : ℝ) := by
      have hr_four_le_one : r ^ 4 ≤ 1 := by
        nlinarith [hr_sq_le_one, sq_nonneg (r ^ 2)]
      calc
        hdpHansonWrightConstant * θ ^ 2 * K ^ 4 * (m : ℝ)
            = hdpHansonWrightConstant * l ^ 2 * K ^ 4 * (r ^ 4 / (m : ℝ)) := by
              dsimp [θ, a]
              field_simp [hmR_pos.ne']
        _ ≤ hdpHansonWrightConstant * l ^ 2 * K ^ 4 * (1 / (m : ℝ)) := by
          have hcoef_nonneg : 0 ≤ hdpHansonWrightConstant * l ^ 2 * K ^ 4 := by
            unfold hdpHansonWrightConstant
            positivity
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hr_four_le_one hmR_pos.le) hcoef_nonneg
        _ = hdpHansonWrightConstant * l ^ 2 * K ^ 4 / (m : ℝ) := by ring
    rw [hcgf_eq]
    exact hcgf_unit.trans hmain_le
end RMT
