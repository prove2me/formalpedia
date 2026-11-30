-- Prove2me | solution 1 for RMT.sampleCovarianceDeviationHdpScale_le_max_hdp_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:15.424362+00:00
-- url     : https://prove2.me/submissions/c78079e8-b165-4b67-875e-195ee9d172fe

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_33.hex_76.Thm_RMT_hdpHansonWrightConstant_pos
import Theorems.hex_26.hex_25.Thm_RMT_two_mul_scale_le_max_of_scale_bounds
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} (hm : 0 < m)
    {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t)
    (hK_lower : 1 / (4 * exp 1 ^ 2) ≤ K ^ 2) :
    2 * sampleCovarianceDeviationHdpScale m n K t ≤
      max ((twoSidedSubgaussianMatricesConstant * K ^ 2 * (√(n : ℝ) + t)) / √(m : ℝ))
        (((twoSidedSubgaussianMatricesConstant * K ^ 2 * (√(n : ℝ) + t)) /
          √(m : ℝ)) ^ 2) := by
  let C0 : ℝ := hdpHansonWrightConstant
  let D : ℝ := sampleCovarianceDeviationScaleConstant
  let C : ℝ := twoSidedSubgaussianMatricesConstant
  let k0 : ℝ := 1 / (4 * exp 1 ^ 2)
  let S : ℝ := √(n : ℝ) + t
  let Y : ℝ := S / √(m : ℝ)
  let X : ℝ := K ^ 2 * Y
  let q : ℝ := 4 * C0 * (17 * (n : ℝ) + t ^ 2)
  have hmR_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_m_pos : 0 < √(m : ℝ) := sqrt_pos.mpr hmR_pos
  have hsqrt_m_ne : √(m : ℝ) ≠ 0 := hsqrt_m_pos.ne'
  have hsqrt_m_sq : √(m : ℝ) ^ 2 = (m : ℝ) := sq_sqrt hmR_pos.le
  have hC0_pos : 0 < C0 := by
    dsimp [C0]
    exact hdpHansonWrightConstant_pos
  have hC0_nonneg : 0 ≤ C0 := hC0_pos.le
  have hD_ge_one : 1 ≤ D := by
    dsimp [D, sampleCovarianceDeviationScaleConstant, C0]
    dsimp [hdpHansonWrightConstant]
    nlinarith [one_le_exp (by norm_num : (0 : ℝ) ≤ 1), sq_nonneg (exp 1)]
  have hD_nonneg : 0 ≤ D := le_trans (by norm_num : (0 : ℝ) ≤ 1) hD_ge_one
  have hexp_ge_one : 1 ≤ exp 1 := one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hexp_sq_ge_one : 1 ≤ exp 1 ^ 2 := by
    nlinarith [hexp_ge_one, exp_pos 1]
  have hexp_sq_pos : 0 < exp 1 ^ 2 := by positivity
  have hD_ge_exp_sq : exp 1 ^ 2 ≤ D := by
    dsimp [D, sampleCovarianceDeviationScaleConstant, C0, hdpHansonWrightConstant]
    nlinarith [sq_nonneg (exp 1)]
  have hexp_ne : exp 1 ≠ 0 := (exp_pos 1).ne'
  have hC_nonneg : 0 ≤ C := by
    dsimp [C, twoSidedSubgaussianMatricesConstant]
    positivity
  have hk0_pos : 0 < k0 := by
    dsimp [k0]
    positivity
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    positivity
  have hY_nonneg : 0 ≤ Y := by
    dsimp [Y]
    positivity
  have hX_nonneg : 0 ≤ X := by
    dsimp [X]
    positivity
  have hY_le : Y ≤ X / k0 := by
    have hone_le : 1 ≤ K ^ 2 / k0 := by
      rw [le_div_iff₀ hk0_pos]
      simpa [k0] using hK_lower
    calc
      Y ≤ (K ^ 2 / k0) * Y := le_mul_of_one_le_left hY_nonneg hone_le
      _ = X / k0 := by
        dsimp [X]
        field_simp [hk0_pos.ne']
  have hC_D : 4 * D ≤ C := by
    dsimp [C, twoSidedSubgaussianMatricesConstant]
    linarith
  have hCk0 : 1 ≤ C * k0 := by
    have h_eq : C * k0 = D / exp 1 ^ 2 := by
      dsimp [C, k0, twoSidedSubgaussianMatricesConstant]
      field_simp [hexp_ne]
      ring
    rw [h_eq]
    rw [le_div_iff₀ hexp_sq_pos]
    simpa using hD_ge_exp_sq
  have hC_sq : 4 * D ≤ C ^ 2 * k0 := by
    have h_eq : C ^ 2 * k0 = 4 * D ^ 2 / exp 1 ^ 2 := by
      dsimp [C, k0, twoSidedSubgaussianMatricesConstant]
      field_simp [hexp_ne]
      ring
    rw [h_eq]
    rw [le_div_iff₀ hexp_sq_pos]
    nlinarith [hD_ge_exp_sq, hD_nonneg]
  have hS_sq_base : (n : ℝ) + t ^ 2 ≤ S ^ 2 := by
    have hsqrt_n_sq : √(n : ℝ) ^ 2 = (n : ℝ) :=
      sq_sqrt (Nat.cast_nonneg n)
    have hnt : 0 ≤ 2 * √(n : ℝ) * t := by positivity
    dsimp [S]
    nlinarith [hsqrt_n_sq, hnt]
  have hsum_le : 17 * (n : ℝ) + t ^ 2 ≤ 17 * S ^ 2 := by
    have ht_sq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
    calc
      17 * (n : ℝ) + t ^ 2 ≤ 17 * ((n : ℝ) + t ^ 2) := by
        nlinarith
      _ ≤ 17 * S ^ 2 := mul_le_mul_of_nonneg_left hS_sq_base (by norm_num)
  have hq_le : q ≤ D * S ^ 2 := by
    have h68_le_D : 68 * C0 ≤ D := by
      dsimp [D, sampleCovarianceDeviationScaleConstant, C0]
      linarith
    calc
      q = 4 * C0 * (17 * (n : ℝ) + t ^ 2) := rfl
      _ ≤ 4 * C0 * (17 * S ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 68 * C0 * S ^ 2 := by ring
      _ ≤ D * S ^ 2 := mul_le_mul_of_nonneg_right h68_le_D (sq_nonneg S)
  have hq_nonneg : 0 ≤ q := by
    dsimp [q, C0]
    positivity
  have hq_div_le : q / (m : ℝ) ≤ D * Y ^ 2 := by
    calc
      q / (m : ℝ) ≤ D * S ^ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_right hq_le hmR_pos.le
      _ = D * Y ^ 2 := by
        dsimp [Y]
        field_simp [hsqrt_m_ne]
        rw [hsqrt_m_sq]
  have hsqrt_le : √(q / (m : ℝ)) ≤ D * Y := by
    have hDY_nonneg : 0 ≤ D * Y := mul_nonneg hD_nonneg hY_nonneg
    rw [sqrt_le_left hDY_nonneg]
    calc
      q / (m : ℝ) ≤ D * Y ^ 2 := hq_div_le
      _ ≤ (D * Y) ^ 2 := by
        have hD_le_Dsq : D ≤ D ^ 2 := by
          have hmul := mul_le_mul hD_ge_one (le_refl D) hD_nonneg hD_nonneg
          simpa [pow_two] using hmul
        calc
          D * Y ^ 2 ≤ D ^ 2 * Y ^ 2 :=
            mul_le_mul_of_nonneg_right hD_le_Dsq (sq_nonneg Y)
          _ = (D * Y) ^ 2 := by ring
  have hscale_pre :
      2 * sampleCovarianceDeviationHdpScale m n K t ≤ 2 * D * X + 2 * D * Y * X := by
    have hinner :
        sampleCovarianceDeviationHdpScale m n K t ≤ D * X + D * Y * X := by
      calc
        sampleCovarianceDeviationHdpScale m n K t
            = K ^ 2 * (√(q / (m : ℝ)) + q / (m : ℝ)) := by
              dsimp [sampleCovarianceDeviationHdpScale, q, C0]
        _ ≤ K ^ 2 * (D * Y + D * Y ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hsqrt_le hq_div_le) (sq_nonneg K)
        _ = D * X + D * Y * X := by
            dsimp [X]
            ring
    calc
      2 * sampleCovarianceDeviationHdpScale m n K t
          ≤ 2 * (D * X + D * Y * X) :=
            mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ = 2 * D * X + 2 * D * Y * X := by ring
  have hmax :=
    two_mul_scale_le_max_of_scale_bounds
      (D := D) (C := C) (k0 := k0) (X := X) (Y := Y)
      hD_nonneg hC_nonneg hk0_pos hX_nonneg hY_nonneg hY_le hC_D hCk0 hC_sq
  calc
    2 * sampleCovarianceDeviationHdpScale m n K t
        ≤ 2 * D * X + 2 * D * Y * X := hscale_pre
    _ ≤ max (C * X) ((C * X) ^ 2) := hmax
    _ = max ((twoSidedSubgaussianMatricesConstant * K ^ 2 * (√(n : ℝ) + t)) /
          √(m : ℝ))
        (((twoSidedSubgaussianMatricesConstant * K ^ 2 * (√(n : ℝ) + t)) /
          √(m : ℝ)) ^ 2) := by
        dsimp [C, X, Y, S]
        ring_nf
end RMT
