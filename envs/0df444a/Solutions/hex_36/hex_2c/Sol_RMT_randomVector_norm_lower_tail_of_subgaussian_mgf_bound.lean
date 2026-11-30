-- Prove2me | solution 1 for RMT.randomVector_norm_lower_tail_of_subgaussian_mgf_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:43.279321+00:00
-- url     : https://prove2.me/submissions/a793a52a-90c8-4094-a3bb-a40e6ef9e7c7

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_47.hex_cc.Thm_RMT_frobeniusNorm_one_sq
import Theorems.hex_2f.hex_99.Thm_RMT_operatorNorm_one_le
import Theorems.hex_f2.hex_67.Thm_RMT_operatorNorm_one_pos_of_pos
import Theorems.hex_33.hex_94.Thm_RMT_probability_ge_of_lower_tail_real_le
import Theorems.hex_f6.hex_d5.Thm_RMT_one_div_four_exp_sq_le_sq_of_subgaussian_second_moment_one
import Theorems.hex_a7.hex_ad.Thm_RMT_randomVector_bad_event_subset_quadratic_tail
import Theorems.hex_ec.hex_0a.Thm_RMT_randomVector_quadratic_tail_rhs_le
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_fe.hex_ed.Thm_HansonWright_frobeniusNorm_nonneg
import Theorems.hex_7b.hex_56.Thm_HansonWright_hanson_wright_inequality
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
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
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {K : ℝ}
    (hK : 0 < K) (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ)
    (hsecond : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1) :
    ∀ t : ℝ, 0 < t →
      (μ {ω | √(n : ℝ) - t ≤ ‖HansonWright.randomVector X ω‖}).toReal ≥
        1 - 2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by
  let C0 : ℝ := hdpHansonWrightConstant
  have hC0_pos : 0 < C0 := by
    dsimp [C0, hdpHansonWrightConstant]
    positivity
  have hexp_pos : 0 < exp 1 := exp_pos 1
  have hexp_ge_one : 1 ≤ exp 1 := one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hexp_le_eight : exp 1 ≤ 8 := by
    nlinarith [exp_one_lt_three.le]
  have hC0_domain : 4 * exp 1 ≤ C0 := by
    dsimp [C0, hdpHansonWrightConstant]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge_one
      (by positivity : 0 ≤ 4 * exp 1)
    nlinarith
  have hC0_diag_quad : 8 * exp 1 ^ 3 ≤ C0 := by
    dsimp [C0, hdpHansonWrightConstant]
    have hmul := mul_le_mul_of_nonneg_left hexp_le_eight
      (by positivity : 0 ≤ 8 * exp 1 ^ 2)
    nlinarith
  have hC0_ge_offdiag : 16 * exp 1 ≤ C0 := by
    dsimp [C0, hdpHansonWrightConstant]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge_one
      (by positivity : 0 ≤ 16 * exp 1)
    nlinarith
  have hC0_ge_one : 1 ≤ C0 := by
    dsimp [C0, hdpHansonWrightConstant]
    nlinarith [hexp_ge_one, sq_nonneg (exp 1)]
  have hC0_sq_ge : C0 ≤ C0 ^ 2 := by
    have hC0_nonneg : 0 ≤ C0 := hC0_pos.le
    have hmul := mul_le_mul hC0_ge_one (le_refl C0) hC0_nonneg hC0_nonneg
    simpa [pow_two] using hmul
  have hC0_offdiag_domain : 16 * exp 1 ≤ C0 ^ 2 :=
    hC0_ge_offdiag.trans hC0_sq_ge
  have hC0_offdiag_quad : 64 * exp 1 ^ 2 ≤ C0 := by
    dsimp [C0, hdpHansonWrightConstant]
    nlinarith [sq_nonneg (exp 1)]
  have hK2 : 0 < 2 * K := by positivity
  have hX_sq_int : ∀ i, Integrable (fun ω => X i ω ^ 2) μ := by
    intro i
    exact integrable_pow_of_integrable_exp_mul
      (X := X i) (t := 1) one_ne_zero
      (by simpa using (hX_subG i).integrable_exp_mul 1)
      (by simpa using (hX_subG i).integrable_exp_mul (-1)) 2
  have hF_pos : 0 < HansonWright.frobeniusNorm (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hsq := frobeniusNorm_one_sq (n := n)
    have hnR_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hnonneg :=
      HansonWright.frobeniusNorm_nonneg (1 : Matrix (Fin n) (Fin n) ℝ)
    nlinarith
  have hF_sq :
      HansonWright.frobeniusNorm (1 : Matrix (Fin n) (Fin n) ℝ) ^ 2 = (n : ℝ) :=
    frobeniusNorm_one_sq
  have hOp_pos : 0 < HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ) :=
    operatorNorm_one_pos_of_pos hn
  have hOp_le : HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 :=
    operatorNorm_one_le
  let i0 : Fin n := ⟨0, hn⟩
  have hK_lower : 1 / (4 * exp 1 ^ 2) ≤ K ^ 2 :=
    one_div_four_exp_sq_le_sq_of_subgaussian_second_moment_one hK
      (hX_subG i0) (hsecond i0)
  intro t ht
  by_cases ht_big : √(n : ℝ) ≤ t
  · have hset :
        {ω | √(n : ℝ) - t ≤ ‖HansonWright.randomVector X ω‖} = Set.univ := by
      ext ω
      constructor
      · intro
        trivial
      · intro
        exact (sub_nonpos.mpr ht_big).trans (norm_nonneg _)
    rw [hset, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
    have hnonneg : 0 ≤ 2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by
      positivity
    linarith
  · have ht_le : t ≤ √(n : ℝ) := le_of_not_ge ht_big
    have htail :=
      HansonWright.hanson_wright_inequality (μ := μ)
        (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (X := X)
        (K := 2 * K) (C := C0) (t := √(n : ℝ) * t)
        hK2 hC0_pos hC0_domain hC0_diag_quad hC0_offdiag_domain hC0_offdiag_quad
        hF_pos hOp_pos h_indep hX_subG (by positivity)
    have htail_bound :
        (μ {ω | √(n : ℝ) * t ≤
          |HansonWright.centeredQuadraticForm μ (1 : Matrix (Fin n) (Fin n) ℝ) X ω|}).toReal ≤
          2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by
      have htail' := htail.trans
        (randomVector_quadratic_tail_rhs_le (n := n) hn hK ht ht_le hK_lower
          (O := HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ))
          (F := HansonWright.frobeniusNorm (1 : Matrix (Fin n) (Fin n) ℝ))
          hOp_pos hOp_le hF_sq)
      simpa [C0] using htail'
    have hbad_subset :=
      randomVector_bad_event_subset_quadratic_tail (μ := μ) (X := X)
        hX_sq_int hsecond ht.le ht_le
    have hbad_tail :
        (μ {ω | ‖HansonWright.randomVector X ω‖ < √(n : ℝ) - t}).toReal ≤
          2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by
      exact (ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono hbad_subset)).trans htail_bound
    exact probability_ge_of_lower_tail_real_le
      (μ := μ) (X := fun ω => ‖HansonWright.randomVector X ω‖)
      (B := √(n : ℝ) - t) hbad_tail
end RMT
