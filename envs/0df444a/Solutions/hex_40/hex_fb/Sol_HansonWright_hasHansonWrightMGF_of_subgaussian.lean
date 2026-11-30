-- Prove2me | solution 1 for HansonWright.hasHansonWrightMGF_of_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:14:55.269411+00:00
-- url     : https://prove2.me/submissions/eb043957-611c-4def-b2d5-63d8035ab116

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
import Theorems.hex_19.hex_dd.Thm_HansonWright_randomQuadraticForm_aemeasurable
import Theorems.hex_66.hex_26.Thm_HansonWright_diagonalCenteredQuadraticForm_cgf_le
import Theorems.hex_2b.hex_f0.Thm_HansonWright_diagonalCenteredQuadraticForm_integrable_exp
import Theorems.hex_97.hex_7a.Thm_HansonWright_centeredQuadraticForm_eq_diagonal_add_offDiagonal
import Theorems.hex_ff.hex_37.Thm_HansonWright_integrable_exp_quadraticForm_offDiagonal
import Theorems.hex_e0.hex_0c.Thm_HansonWright_integral_exp_quadraticForm_offDiagonal_le
import Theorems.hex_38.hex_a7.Thm_HansonWright_exp_add_le_average_exp_two
import Theorems.hex_22.hex_20.Thm_HansonWright_abs_two_mul_le_inv_quarter_of_abs_le
import Theorems.hex_d8.hex_d8.Thm_HansonWright_offDiagonal_small_two_mul_of_abs_le
import Theorems.hex_79.hex_d6.Thm_HansonWright_offDiagonal_exponent_two_mul_le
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
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → Ω → ℝ}
    {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hC_domain : 4 * exp 1 ≤ C)
    (hC_diag_quad : 8 * exp 1 ^ 3 ≤ C)
    (hC_offdiag_domain : 16 * exp 1 ≤ C ^ 2)
    (hC_offdiag_quad : 64 * exp 1 ^ 2 ≤ C)
    (hOp : 0 < operatorNorm A)
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ) :
    HasHansonWrightMGF μ A X K C := by
  let D : Ω → ℝ := diagonalCenteredQuadraticForm μ A X
  let O : Ω → ℝ := fun ω => quadraticForm (offDiagonalMatrix A) (fun i => X i ω)
  let B : ℝ → ℝ := fun l => C * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2
  have hX_meas : ∀ i, AEMeasurable (X i) μ := fun i => (hX_subG i).aemeasurable
  have hKsq_op_pos : 0 < K ^ 2 * operatorNorm A := by positivity
  have hCq_pos : 0 < C / 4 := by positivity
  have hCq_domain : exp 1 ≤ C / 4 := by linarith
  have hCq_quad : 2 * exp 1 ^ 3 ≤ C / 4 := by linarith
  have hcenter_eq :
      centeredQuadraticForm μ A X = fun ω => D ω + O ω := by
    dsimp [D, O]
    exact centeredQuadraticForm_eq_diagonal_add_offDiagonal A h_indep hX_subG
  have hD_ae : AEMeasurable D μ := by
    dsimp [D, diagonalCenteredQuadraticForm]
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      ((((hX_meas i).pow_const 2).sub_const _).const_mul _)
  have hO_ae : AEMeasurable O μ := by
    dsimp [O]
    exact randomQuadraticForm_aemeasurable (offDiagonalMatrix A) hX_meas
  have hmain : ∀ l : ℝ, |l| ≤ (2 * C * K ^ 2 * operatorNorm A)⁻¹ →
      Integrable (fun ω => exp (l * centeredQuadraticForm μ A X ω)) μ ∧
        ∫ ω, exp (l * centeredQuadraticForm μ A X ω) ∂μ ≤ exp (B l) := by
    intro l hl
    have hden_eq : 2 * C * (K ^ 2 * operatorNorm A) =
        2 * C * K ^ 2 * operatorNorm A := by ring
    have hl_a : |l| ≤ (2 * C * (K ^ 2 * operatorNorm A))⁻¹ := by
      rw [hden_eq]
      exact hl
    have hdiag_domain_a :
        |2 * l| ≤ (2 * (C / 4) * (K ^ 2 * operatorNorm A))⁻¹ :=
      abs_two_mul_le_inv_quarter_of_abs_le
        (a := K ^ 2 * operatorNorm A) (C := C) (l := l) hKsq_op_pos hC hl_a
    have hdiag_domain :
        |2 * l| ≤ (2 * (C / 4) * K ^ 2 * operatorNorm A)⁻¹ := by
      simpa [mul_assoc] using hdiag_domain_a
    have hD_int : Integrable (fun ω => exp ((2 * l) * D ω)) μ := by
      dsimp [D]
      exact diagonalCenteredQuadraticForm_integrable_exp
        (A := A) (X := X) (K := K) (C := C / 4) (θ := 2 * l)
        hK hCq_pos hCq_domain hOp h_indep hX_subG hdiag_domain
    have hD_cgf :
        cgf D μ (2 * l) ≤ B l := by
      have hbase :=
        diagonalCenteredQuadraticForm_cgf_le
          (A := A) (X := X) (K := K) (C := C / 4) (θ := 2 * l)
          hK hCq_pos hCq_domain hCq_quad hOp h_indep hX_subG hdiag_domain
      dsimp [D, B] at hbase ⊢
      calc
        cgf (diagonalCenteredQuadraticForm μ A X) μ (2 * l)
            ≤ (C / 4) * (2 * l) ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := hbase
        _ = C * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by ring
    have hD_mgf_le : ∫ ω, exp ((2 * l) * D ω) ∂μ ≤ exp (B l) := by
      change mgf D μ (2 * l) ≤ exp (B l)
      rw [← exp_cgf hD_int]
      exact exp_le_exp.mpr hD_cgf
    have hsmall_offdiag :
        (K ^ 2 * (4 * (2 * l)) ^ 2 / 2) * K ^ 2 *
            operatorNorm A ^ 2 * exp 1 ≤ 1 / 2 :=
      offDiagonal_small_two_mul_of_abs_le hK hC hOp hC_offdiag_domain hl
    have hO_int : Integrable (fun ω => exp ((2 * l) * O ω)) μ := by
      dsimp [O]
      exact integrable_exp_quadraticForm_offDiagonal
        (A := A) (X := X) (K := K) (l := 2 * l)
        h_indep hX_subG (lt_of_le_of_lt hsmall_offdiag (by norm_num))
    have hO_mgf_le : ∫ ω, exp ((2 * l) * O ω) ∂μ ≤ exp (B l) := by
      have hbase :=
        integral_exp_quadraticForm_offDiagonal_le
          (A := A) (X := X) (K := K) (l := 2 * l)
          h_indep hX_subG hsmall_offdiag
      have hexp_le :
          exp (exp 1 ^ 2 * (4 * (2 * l)) ^ 2 * K ^ 4 *
              frobeniusNorm A ^ 2) ≤ exp (B l) := by
        apply exp_le_exp.mpr
        dsimp [B]
        exact offDiagonal_exponent_two_mul_le
          (K := K) (C := C) (F := frobeniusNorm A) (l := l) hC_offdiag_quad
      dsimp [O]
      exact hbase.trans hexp_le
    let R : Ω → ℝ :=
      fun ω => (exp ((2 * l) * D ω) + exp ((2 * l) * O ω)) / 2
    have hR_int : Integrable R μ := by
      dsimp [R]
      exact (hD_int.add hO_int).div_const 2
    have hleft_aesm :
        AEStronglyMeasurable (fun ω => exp (l * (D ω + O ω))) μ :=
      (((hD_ae.add hO_ae).const_mul l).exp).aestronglyMeasurable
    have hpoint :
        (fun ω => exp (l * (D ω + O ω))) ≤ᵐ[μ] R := by
      filter_upwards with ω
      dsimp [R]
      have hconv := exp_add_le_average_exp_two (l * D ω) (l * O ω)
      convert hconv using 1 <;> ring_nf
    have hDO_int : Integrable (fun ω => exp (l * (D ω + O ω))) μ := by
      refine Integrable.mono' hR_int hleft_aesm ?_
      filter_upwards [hpoint] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)]
      exact hω
    have hcenter_int : Integrable (fun ω => exp (l * centeredQuadraticForm μ A X ω)) μ :=
      hDO_int.congr (ae_of_all _ fun ω => by
        change exp (l * (D ω + O ω)) = exp (l * centeredQuadraticForm μ A X ω)
        rw [← congrFun hcenter_eq ω])
    have hDO_integral_le :
        ∫ ω, exp (l * (D ω + O ω)) ∂μ ≤ exp (B l) := by
      have hmono : ∫ ω, exp (l * (D ω + O ω)) ∂μ ≤ ∫ ω, R ω ∂μ :=
        integral_mono_ae hDO_int hR_int hpoint
      have hR_integral :
          ∫ ω, R ω ∂μ =
            (∫ ω, exp ((2 * l) * D ω) ∂μ +
              ∫ ω, exp ((2 * l) * O ω) ∂μ) / 2 := by
        dsimp [R]
        rw [integral_div]
        rw [integral_add hD_int hO_int]
      have hsum_le :
          ∫ ω, exp ((2 * l) * D ω) ∂μ +
              ∫ ω, exp ((2 * l) * O ω) ∂μ ≤
            exp (B l) + exp (B l) :=
        add_le_add hD_mgf_le hO_mgf_le
      calc
        ∫ ω, exp (l * (D ω + O ω)) ∂μ ≤ ∫ ω, R ω ∂μ := hmono
        _ = (∫ ω, exp ((2 * l) * D ω) ∂μ +
              ∫ ω, exp ((2 * l) * O ω) ∂μ) / 2 := hR_integral
        _ ≤ (exp (B l) + exp (B l)) / 2 :=
          div_le_div_of_nonneg_right hsum_le (by norm_num)
        _ = exp (B l) := by ring
    have hcenter_integral_le :
        ∫ ω, exp (l * centeredQuadraticForm μ A X ω) ∂μ ≤ exp (B l) := by
      calc
        ∫ ω, exp (l * centeredQuadraticForm μ A X ω) ∂μ
            = ∫ ω, exp (l * (D ω + O ω)) ∂μ := by
              apply integral_congr_ae
              filter_upwards with ω
              rw [congrFun hcenter_eq ω]
        _ ≤ exp (B l) := hDO_integral_le
    exact ⟨hcenter_int, hcenter_integral_le⟩
  refine ⟨?_, ?_⟩
  · intro l hl
    have hres := hmain l hl
    have hmgf_pos : 0 < mgf (centeredQuadraticForm μ A X) μ l := mgf_pos hres.1
    have hmgf_le : mgf (centeredQuadraticForm μ A X) μ l ≤ exp (B l) := by
      simpa [mgf] using hres.2
    calc
      cgf (centeredQuadraticForm μ A X) μ l
          = log (mgf (centeredQuadraticForm μ A X) μ l) := rfl
      _ ≤ log (exp (B l)) := log_le_log hmgf_pos hmgf_le
      _ = C * l ^ 2 * K ^ 4 * frobeniusNorm A ^ 2 := by
        dsimp [B]
        rw [log_exp]
  · intro l hl
    exact (hmain l hl).1
end HansonWright
