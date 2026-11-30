-- Prove2me | solution 1 for Auto.aux_reduction_orientation_one_alpha_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:41:37.545377+00:00
-- url     : https://prove2.me/submissions/fa4c59cf-c2c1-47d1-932e-95e04af888e2

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_54.hex_e6.Thm_Auto_aux_reduction_two_bump_constant
public import Theorems.hex_a3.hex_3d.Thm_Auto_aux_reduction_fixed_scaling_down
public import Theorems.hex_11.hex_b0.Thm_Auto_aux_reduction_fixed_scaling_up
public import Theorems.hex_a6.hex_d8.Thm_Auto_aux_reduction_bracket_product_integrable
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₀lam : t₀ ≤ lam) :
    (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)) ≤
      2 ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁) := by
  let A : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) lam w₀
  let D : ℝ := scaledBracketBumpReal (7 / 6 : ℝ) t₁ (Real.sqrt 2 * w₁)
  let f : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D
  let g : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t₀ p * D
  have hD : 0 ≤ D := by
    dsimp [D]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
  have hA : 0 ≤ A := by
    dsimp [A]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have hg0 : Integrable (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ p) :=
    aux_reduction_bracket_product_integrable w₀ lam t₀ hlam ht₀
  have hg : Integrable g := by
    simpa [g] using hg0.mul_const D
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    exact mul_nonneg
      (mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
        (aux_scaledBracketBumpReal_nonneg _ _ _ ht₀)) hD
  have hpoint (p : ℝ) : f p ≤ g p := by
    dsimp [f, g]
    have hmid := aux_reduction_fixed_scaling_up t₀ p ht₀
    calc
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D =
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
            (scaledBracketBumpReal (7 / 6 : ℝ) t₀ (Real.sqrt 2 * p) * D) := by ring
      _ ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
            (scaledBracketBumpReal (7 / 6 : ℝ) t₀ p * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmid hD)
          (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
      _ = scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₀ p * D := by ring
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, g p :=
    integral_mono_of_nonneg (ae_of_all _ hfnon) hg (ae_of_all _ hpoint)
  have hgnon (p : ℝ) : 0 ≤
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ p := by
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht₀)
  have htwoRaw := twoBumpEstimate (-w₀) 0 lam t₀ (7 / 6 : ℝ) (7 / 6 : ℝ)
    hlam ht₀ ht₀lam (by norm_num) (by norm_num)
  have htwo : (∫ p : ℝ,
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ p) ≤
      C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) * A := by
    rw [← abs_of_nonneg (integral_nonneg hgnon)]
    calc
      |∫ p : ℝ,
          scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
            scaledBracketBumpReal (7 / 6 : ℝ) t₀ p| =
          |∫ p : ℝ,
            scaledBracketBumpReal (7 / 6 : ℝ) lam ((-w₀) - p) *
              scaledBracketBumpReal (7 / 6 : ℝ) t₀ (0 - p)| := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with p
        rw [show (-w₀) - p = -(w₀ + p) by ring,
          show 0 - p = -p by ring,
          aux_scaledBracketBumpReal_neg, aux_scaledBracketBumpReal_neg]
      _ ≤ C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) *
          scaledBracketBumpReal (min (7 / 6 : ℝ) (7 / 6 : ℝ)) lam ((-w₀) - 0) := htwoRaw
      _ = C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) * A := by
        dsimp [A]
        rw [min_self, show -w₀ - 0 = -w₀ by ring, aux_scaledBracketBumpReal_neg]
  have hval : (∫ p : ℝ, g p) =
      (∫ p : ℝ,
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₀ p) * D := by
    simpa [g] using (integral_mul_const D (fun p : ℝ =>
      scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
        scaledBracketBumpReal (7 / 6 : ℝ) t₀ p))
  have hC : C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) ≤ 2 ^ (6 : ℕ) :=
    aux_reduction_two_bump_constant.le
  have hCnon : 0 ≤ C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) := by
    norm_num [C_twoBumpEstimate]
    positivity
  have hscale : A ≤ 2 * scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) := by
    dsimp [A]
    convert aux_reduction_fixed_scaling_down lam (Real.sqrt 2 * w₀) hlam using 1;
      field_simp [Real.sqrt_ne_zero']
  have htarget : 0 ≤ scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) * D := by
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam) hD
  change (∫ p : ℝ, f p) ≤ _
  calc
    (∫ p : ℝ, f p) ≤ ∫ p : ℝ, g p := hint
    _ = (∫ p : ℝ,
        scaledBracketBumpReal (7 / 6 : ℝ) lam (w₀ + p) *
          scaledBracketBumpReal (7 / 6 : ℝ) t₀ p) * D := hval
    _ ≤ (C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) * A) * D :=
      mul_le_mul_of_nonneg_right htwo hD
    _ ≤ (C_twoBumpEstimate (7 / 6 : ℝ) (7 / 6 : ℝ) * (2 *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀))) * D := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hCnon) hD
    _ ≤ ((2 ^ (6 : ℕ) : ℝ) * (2 *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀))) * D := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC
          (mul_nonneg (by norm_num) (aux_scaledBracketBumpReal_nonneg _ _ _ hlam))) hD
    _ ≤ 2 ^ (9 : ℕ) *
        scaledBracketBumpReal (7 / 6 : ℝ) lam (Real.sqrt 2 * w₀) * D := by
      have hp6 : ((2 : ℝ) ^ (6 : ℕ)) = 64 := by norm_num
      have hp9 : ((2 : ℝ) ^ (9 : ℕ)) = 512 := by norm_num
      rw [hp6, hp9]
      nlinarith [htarget]
end Auto
