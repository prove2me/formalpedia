-- Prove2me | solution 1 for Auto.aux_caseOne_m1_integrand_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:28.95839+00:00
-- url     : https://prove2.me/submissions/10584160-0852-4470-abe9-fc02f97d7105

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_75.hex_cd.Thm_Auto_aux_caseOne_m1_sqrt_arg_le
public import Theorems.hex_13.hex_9a.Thm_Auto_aux_caseOne_m1_product_integrable
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    Integrable (fun p : ℝ =>
      (scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) := by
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
  have hmajor : Integrable (fun p : ℝ => D * (g₀ p + g₁ p)) :=
    (hg₀.add hg₁).const_mul D
  refine hmajor.mono_nonneg ?_ (ae_of_all _ ?_) (ae_of_all _ ?_)
  · apply Continuous.aestronglyMeasurable
    have hfirstBase : Continuous (fun p : ℝ => 1 + |lam⁻¹ * (w₀ + p)|) := by fun_prop
    have hsecondBase : Continuous (fun p : ℝ => 1 + |t₀⁻¹ * (Real.sqrt 2 * p)|) := by
      fun_prop
    have hfirst : Continuous (fun p : ℝ =>
        scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) := by
      have hconst : Continuous (fun _ : ℝ => scaledBracketBumpReal 2 lam w₀) := continuous_const
      have hvar : Continuous (fun p : ℝ => scaledBracketBumpReal 2 lam (w₀ + p)) := by
        unfold scaledBracketBumpReal
        apply continuous_const.mul
        rw [continuous_iff_continuousAt]
        intro p
        exact hfirstBase.continuousAt.rpow_const (Or.inl (by positivity))
      exact hconst.add hvar
    have hsecond : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hsecondBase.continuousAt.rpow_const (Or.inl (by positivity))
    exact (hfirst.mul hsecond).mul continuous_const
  · intro p
    apply mul_nonneg
    · apply mul_nonneg
      · apply add_nonneg <;> apply aux_scaledBracketBumpReal_nonneg <;> exact hlam
      · exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₀
    · exact aux_scaledBracketBumpReal_nonneg _ _ _ ht₁
  · intro p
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
end Auto
