-- Prove2me | solution 1 for Auto.aux_caseOne_m1_orientation_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:23.848041+00:00
-- url     : https://prove2.me/submissions/739a449d-980b-4df5-b311-22b8c39c5b4a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_75.hex_cd.Thm_Auto_aux_caseOne_m1_sqrt_arg_le
public import Theorems.hex_66.hex_00.Thm_Auto_aux_caseOne_m1_simul_rescale
public import Theorems.hex_13.hex_9a.Thm_Auto_aux_caseOne_m1_product_integrable
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_04.hex_65.Thm_Auto_aux_integral_scaledBracketBumpReal_eq
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₀lam : t₀ ≤ lam) :
    (∫ p : ℝ,
      (scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) ≤
      2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (Real.sqrt 2 * w₁) := by
  let A₀ : ℝ := scaledBracketBumpReal (3 / 2 : ℝ) lam w₀
  let D : ℝ := scaledBracketBumpReal (3 / 2 : ℝ) t₁ (Real.sqrt 2 * w₁)
  let f : ℝ → ℝ := fun p =>
    (scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
        scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)
  let g₀ : ℝ → ℝ := fun p => A₀ * scaledBracketBumpReal (3 / 2 : ℝ) t₀ p
  let g₁ : ℝ → ℝ := fun p =>
    scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + p) *
      scaledBracketBumpReal (3 / 2 : ℝ) t₀ p
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_le_two : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have hCtwo : 0 ≤ C_twoBumpEstimate (3 / 2) (3 / 2) := by
    unfold C_twoBumpEstimate
    norm_num
    positivity
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ hlam
  have hD : 0 ≤ D := by
    dsimp [D]
    exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
  have hg₀ : Integrable g₀ := by
    have hbase := aux_integrable_scaledBracketBumpReal (3 / 2 : ℝ) t₀ (by norm_num) ht₀
    simpa [g₀] using hbase.const_mul A₀
  have hg₁ : Integrable g₁ := by
    simpa [g₁] using aux_caseOne_m1_product_integrable w₀ lam t₀ hlam ht₀
  have hfnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    apply mul_nonneg
    · apply mul_nonneg
      · apply add_nonneg <;> apply aux_scaledBracketBumpReal_nonneg <;> exact hlam
      · exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₀
    · exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
  have hpoint (p : ℝ) : f p ≤ D * (g₀ p + g₁ p) := by
    have hfirst₀ : scaledBracketBumpReal 2 lam w₀ ≤
        scaledBracketBumpReal (3 / 2 : ℝ) lam w₀ :=
      aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 lam w₀ hlam (by norm_num)
    have hfirst₁ : scaledBracketBumpReal 2 lam (w₀ + p) ≤
        scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + p) :=
      aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 lam (w₀ + p) hlam (by norm_num)
    have hsecond : scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) ≤
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ p :=
      aux_caseOne_m1_sqrt_arg_le (3 / 2 : ℝ) t₀ p (by norm_num) ht₀
    have hthird : scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁) ≤ D := by
      dsimp [D]
      exact aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 t₁
        (Real.sqrt 2 * w₁) ht₁ (by norm_num)
    have hsum : scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p) ≤
        A₀ + scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + p) := by
      dsimp [A₀]
      exact add_le_add hfirst₀ hfirst₁
    have hsumNonneg : 0 ≤ A₀ + scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + p) :=
      add_nonneg hA₀ (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
    have hsecondNonneg : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t₀
        (Real.sqrt 2 * p) := aux_scaledBracketBumpReal_nonneg _ _ _ ht₀
    have hthirdNonneg : 0 ≤ scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
    dsimp [f, g₀, g₁]
    calc
      (scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
            scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁) ≤
          (A₀ + scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + p)) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
              scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum hsecondNonneg) hthirdNonneg
      _ ≤ (A₀ + scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + p)) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₀ p *
              scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsecond hsumNonneg) hthirdNonneg
      _ ≤ (A₀ + scaledBracketBumpReal (3 / 2 : ℝ) lam (w₀ + p)) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₀ p * D := by
            exact mul_le_mul_of_nonneg_left hthird
              (mul_nonneg hsumNonneg
                (aux_scaledBracketBumpReal_nonneg _ _ _ ht₀))
      _ = D * (g₀ p + g₁ p) := by ring
  have hmajor : Integrable (fun p : ℝ => D * (g₀ p + g₁ p)) :=
    (hg₀.add hg₁).const_mul D
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, D * (g₀ p + g₁ p) :=
    integral_mono_of_nonneg (ae_of_all _ hfnon) hmajor (ae_of_all _ hpoint)
  have hmass : (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t₀ p) = 4 := by
    have h := aux_integral_scaledBracketBumpReal_eq (3 / 2 : ℝ) t₀ 0 (by norm_num) ht₀
    calc
      (∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) t₀ p) =
          2 / ((3 / 2 : ℝ) - 1) := by
            simpa [aux_scaledBracketBumpReal_neg] using h
      _ = 4 := by norm_num
  have hg₀val : (∫ p : ℝ, g₀ p) = A₀ * 4 := by
    dsimp [g₀]
    rw [integral_const_mul, hmass]
  have hg₁non (p : ℝ) : 0 ≤ g₁ p := by
    dsimp [g₁]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hlam)
      (aux_scaledBracketBumpReal_nonneg _ _ _ ht₀)
  have htwoRaw := twoBumpEstimate (-w₀) 0 lam t₀ (3 / 2 : ℝ) (3 / 2 : ℝ)
    hlam ht₀ ht₀lam (by norm_num) (by norm_num)
  have hg₁bound : (∫ p : ℝ, g₁ p) ≤
      C_twoBumpEstimate (3 / 2) (3 / 2) * A₀ := by
    rw [← abs_of_nonneg (integral_nonneg hg₁non)]
    calc
      |∫ p : ℝ, g₁ p| =
          |∫ p : ℝ, scaledBracketBumpReal (3 / 2 : ℝ) lam ((-w₀) - p) *
            scaledBracketBumpReal (3 / 2 : ℝ) t₀ (0 - p)| := by
            congr 1
            apply integral_congr_ae
            filter_upwards [] with p
            dsimp [g₁]
            rw [show (-w₀) - p = -(w₀ + p) by ring,
              show 0 - p = -p by ring,
              aux_scaledBracketBumpReal_neg, aux_scaledBracketBumpReal_neg]
      _ ≤ C_twoBumpEstimate (3 / 2) (3 / 2) *
          scaledBracketBumpReal (min (3 / 2 : ℝ) (3 / 2 : ℝ)) lam ((-w₀) - 0) := htwoRaw
      _ = C_twoBumpEstimate (3 / 2) (3 / 2) * A₀ := by
        dsimp [A₀]
        rw [min_self, show -w₀ - 0 = -w₀ by ring, aux_scaledBracketBumpReal_neg]
  have hraw : (∫ p : ℝ, f p) ≤
      (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) * A₀ * D := by
    calc
      (∫ p : ℝ, f p) ≤ ∫ p : ℝ, D * (g₀ p + g₁ p) := hint
      _ = D * ((∫ p : ℝ, g₀ p) + ∫ p : ℝ, g₁ p) := by
        rw [integral_const_mul, integral_add hg₀ hg₁]
      _ ≤ D * (A₀ * 4 + C_twoBumpEstimate (3 / 2) (3 / 2) * A₀) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hg₀val) hg₁bound) hD
      _ = (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) * A₀ * D := by ring
  have hres := aux_caseOne_m1_simul_rescale (3 / 2 : ℝ) (Real.sqrt 2) lam w₀ hsqrt
  have hcore : 0 ≤ (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
      scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) * D := by
    apply mul_nonneg
    · apply mul_nonneg
      · linarith
      · exact aux_scaledBracketBumpReal_nonneg _ _ _ (mul_pos hsqrt hlam)
    · exact hD
  change (∫ p : ℝ, f p) ≤ _
  calc
    (∫ p : ℝ, f p) ≤ (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) * A₀ * D := hraw
    _ = Real.sqrt 2 * ((C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) * D) := by
      dsimp [A₀]
      rw [← hres]
      ring
    _ ≤ 2 * ((C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) * D) :=
      mul_le_mul_of_nonneg_right hsqrt_le_two hcore
    _ = 2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (Real.sqrt 2 * w₁) := by
      dsimp [D]
      ring
end Auto
