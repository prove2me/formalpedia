-- Prove2me | solution 1 for Auto.aux_caseOne_m1_product_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:36.841249+00:00
-- url     : https://prove2.me/submissions/cf4c496d-e45e-4e76-aa76-d530829d1f27

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_86.hex_2e.Thm_Auto_aux_caseOne_m1_le_inv
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (a s₀ s₁ : ℝ) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (3 / 2 : ℝ) s₀ (a + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) s₁ p) := by
  have hbase : Integrable (fun p : ℝ => scaledBracketBumpReal (3 / 2 : ℝ) s₁ p) :=
    aux_integrable_scaledBracketBumpReal (3 / 2 : ℝ) s₁ (by norm_num) hs₁
  refine (hbase.const_mul s₀⁻¹).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    have hleftBase : Continuous (fun p : ℝ => 1 + |s₀⁻¹ * (a + p)|) := by fun_prop
    have hrightBase : Continuous (fun p : ℝ => 1 + |s₁⁻¹ * p|) := by fun_prop
    have hleft : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (3 / 2 : ℝ) s₀ (a + p)) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hleftBase.continuousAt.rpow_const (Or.inl (by positivity))
    have hright : Continuous (fun p : ℝ =>
        scaledBracketBumpReal (3 / 2 : ℝ) s₁ p) := by
      unfold scaledBracketBumpReal
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro p
      exact hrightBase.continuousAt.rpow_const (Or.inl (by positivity))
    exact hleft.mul hright
  · filter_upwards [] with p
    have hleft : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) s₀ (a + p) :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hs₀
    have hright : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) s₁ p :=
      aux_scaledBracketBumpReal_nonneg _ _ _ hs₁
    have hle := aux_caseOne_m1_le_inv (3 / 2 : ℝ) s₀ (a + p) (by norm_num) hs₀
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft hright)]
    calc
      scaledBracketBumpReal (3 / 2 : ℝ) s₀ (a + p) *
          scaledBracketBumpReal (3 / 2 : ℝ) s₁ p ≤
        s₀⁻¹ * scaledBracketBumpReal (3 / 2 : ℝ) s₁ p := by
          nlinarith [mul_le_mul_of_nonneg_right hle hright]
end Auto
