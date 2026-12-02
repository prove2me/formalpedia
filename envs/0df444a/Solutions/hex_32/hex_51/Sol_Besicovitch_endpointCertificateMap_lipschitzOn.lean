-- Prove2me | solution 1 for Besicovitch.endpointCertificateMap_lipschitzOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:22.403807+00:00
-- url     : https://prove2.me/submissions/80c577bc-85d9-4e44-8a4d-d1baa74af207

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_4c.hex_12.Thm_Besicovitch_endpointMapPolynomial_derivative_coefficientL1Norm_lt
public import Theorems.hex_bf.hex_43.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_sub_le_derivFirst
public import Theorems.hex_3b.hex_96.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_sub_le_derivSecond
public import Theorems.hex_60.hex_fa.Thm_Besicovitch_DenseBivariatePolynomial_coefficientL1Norm_nonneg
public import Theorems.hex_96.hex_d6.Thm_Besicovitch_DenseUnivariate_coefficientL1Norm_nonneg

section
@[expose] public section
noncomputable section
open Function NNReal Set
namespace Besicovitch
namespace DenseEndpoint
open DenseBivariatePolynomial
end DenseEndpoint
private theorem endpointCertificateMap_coordinate_sub_le (i : Fin 2)
    {x y : EndpointCertificateSpace} (hx : x ∈ endpointCertificateBox)
    (hy : y ∈ endpointCertificateBox) :
    |endpointCertificateMap y i - endpointCertificateMap x i| ≤
      (1 / 10 ^ 9 : ℝ) * ‖y - x‖ := by
  let p := DenseEndpoint.fixedMap i
  let a : ℝ := DenseBivariatePolynomial.coefficientL1Norm
    (DenseBivariatePolynomial.derivFirst p)
  let b : ℝ := DenseBivariatePolynomial.coefficientL1Norm
    (DenseBivariatePolynomial.derivSecond p)
  have hx₀ := abs_apply_le_one_of_mem_endpointCertificateBox hx 0
  have hx₁ := abs_apply_le_one_of_mem_endpointCertificateBox hx 1
  have hy₀ := abs_apply_le_one_of_mem_endpointCertificateBox hy 0
  have hy₁ := abs_apply_le_one_of_mem_endpointCertificateBox hy 1
  have h₀ : |y 0 - x 0| ≤ ‖y - x‖ := by
    rw [← Real.norm_eq_abs]
    simpa only [Pi.sub_apply] using norm_le_pi_norm (y - x) 0
  have h₁ : |y 1 - x 1| ≤ ‖y - x‖ := by
    rw [← Real.norm_eq_abs]
    simpa only [Pi.sub_apply] using norm_le_pi_norm (y - x) 1
  have ha : |DenseBivariatePolynomial.eval p (y 0) (y 1) -
      DenseBivariatePolynomial.eval p (x 0) (y 1)| ≤ a * |y 0 - x 0| :=
    DenseBivariatePolynomial.abs_eval_sub_le_derivFirst p hx₀ hy₀ hy₁
  have hb : |DenseBivariatePolynomial.eval p (x 0) (y 1) -
      DenseBivariatePolynomial.eval p (x 0) (x 1)| ≤ b * |y 1 - x 1| :=
    DenseBivariatePolynomial.abs_eval_sub_le_derivSecond p hx₀ hx₁ hy₁
  have hab : a + b < (1 / 10 ^ 9 : ℝ) := by
    dsimp [a, b, p]
    have h := endpointMapPolynomial_derivative_coefficientL1Norm_lt i
    have h' := (Rat.cast_lt (K := ℝ)).mpr h
    norm_num only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at h'
    norm_num at h' ⊢
    exact h'
  have ha₀ : 0 ≤ a := by
    dsimp [a]
    exact_mod_cast DenseBivariatePolynomial.coefficientL1Norm_nonneg
      (DenseBivariatePolynomial.derivFirst p)
  have hb₀ : 0 ≤ b := by
    dsimp [b]
    exact_mod_cast DenseBivariatePolynomial.coefficientL1Norm_nonneg
      (DenseBivariatePolynomial.derivSecond p)
  rw [endpointCertificateMap]
  change |DenseBivariatePolynomial.eval p (y 0) (y 1) -
    DenseBivariatePolynomial.eval p (x 0) (x 1)| ≤ _
  calc
    _ = |(DenseBivariatePolynomial.eval p (y 0) (y 1) -
          DenseBivariatePolynomial.eval p (x 0) (y 1)) +
        (DenseBivariatePolynomial.eval p (x 0) (y 1) -
          DenseBivariatePolynomial.eval p (x 0) (x 1))| := by ring_nf
    _ ≤ |DenseBivariatePolynomial.eval p (y 0) (y 1) -
          DenseBivariatePolynomial.eval p (x 0) (y 1)| +
        |DenseBivariatePolynomial.eval p (x 0) (y 1) -
          DenseBivariatePolynomial.eval p (x 0) (x 1)| := abs_add_le _ _
    _ ≤ a * |y 0 - x 0| + b * |y 1 - x 1| := add_le_add ha hb
    _ ≤ a * ‖y - x‖ + b * ‖y - x‖ := add_le_add
      (mul_le_mul_of_nonneg_left h₀ ha₀) (mul_le_mul_of_nonneg_left h₁ hb₀)
    _ = (a + b) * ‖y - x‖ := by ring
    _ ≤ (1 / 10 ^ 9 : ℝ) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hab.le (norm_nonneg _)
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    LipschitzOnWith (1 / 10 ^ 9 : ℝ≥0) endpointCertificateMap endpointCertificateBox := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply]
  exact endpointCertificateMap_coordinate_sub_le i hy hx
end Besicovitch
