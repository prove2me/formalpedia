-- Prove2me | solution 1 for Auto.aux_bumpTriangleNat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:21:35.849758+00:00
-- url     : https://prove2.me/submissions/3755a7aa-44f7-4c3e-9b3c-111230518af2

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_50.hex_74.Thm_Auto_aux_scaledBracketBump_le_of_abs_le_mul

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n₀ n₁ : ℕ) {c₀ c₁ u v w s₀ s₁ : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hw : w = c₀ * u + c₁ * v) :
    scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ v ≤
      aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
        (scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ w +
          scaledBracketBump n₀ s₀ w * scaledBracketBump n₁ s₁ v) := by
  have hA₀pos : 0 < 2 * |c₀| := mul_pos (by norm_num) (abs_pos.mpr hc₀)
  have hA₁pos : 0 < 2 * |c₁| := mul_pos (by norm_num) (abs_pos.mpr hc₁)
  have hT₀ : 2 * |c₀| ≤ C_bumpTriangleTilde c₀ c₁ := by
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hT₀inv : (2 * |c₀|)⁻¹ ≤ C_bumpTriangleTilde c₀ c₁ := by
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hT₁ : 2 * |c₁| ≤ C_bumpTriangleTilde c₀ c₁ := by
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hT₁inv : (2 * |c₁|)⁻¹ ≤ C_bumpTriangleTilde c₀ c₁ := by
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hTnonneg : 0 ≤ C_bumpTriangleTilde c₀ c₁ := hA₀pos.le.trans hT₀
  have hCbnonneg : 0 ≤ aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ :=
    (pow_nonneg hTnonneg n₀).trans (le_max_left _ _)
  by_cases hbranch : 2 * |c₀| * |u| ≥ 2 * |c₁| * |v|
  · have hrel : |w| ≤ (2 * |c₀|) * |u| := by
      rw [hw]
      calc
        |c₀ * u + c₁ * v| ≤ |c₀ * u| + |c₁ * v| := abs_add_le _ _
        _ = |c₀| * |u| + |c₁| * |v| := by rw [abs_mul, abs_mul]
        _ ≤ 2 * |c₀| * |u| := by nlinarith
    have hcomp := aux_scaledBracketBump_le_of_abs_le_mul n₀ hn₀ hs₀ hA₀pos hrel
    have hlocal : max ((2 * |c₀|) ^ n₀) ((2 * |c₀|)⁻¹ ^ n₀) ≤
        aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ := by
      apply max_le
      · exact (pow_le_pow_left₀ hA₀pos.le hT₀ n₀).trans (le_max_left _ _)
      · exact (pow_le_pow_left₀ (inv_nonneg.mpr hA₀pos.le) hT₀inv n₀).trans (le_max_left _ _)
    have hprod : scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ v ≤
        aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
          (scaledBracketBump n₀ s₀ w * scaledBracketBump n₁ s₁ v) := by
      calc
        scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ v ≤
            (max ((2 * |c₀|) ^ n₀) ((2 * |c₀|)⁻¹ ^ n₀) * scaledBracketBump n₀ s₀ w) *
              scaledBracketBump n₁ s₁ v := by
          exact mul_le_mul_of_nonneg_right hcomp (aux_scaledBracketBump_nonneg n₁ hs₁ v)
        _ ≤ (aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ * scaledBracketBump n₀ s₀ w) *
              scaledBracketBump n₁ s₁ v := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlocal (aux_scaledBracketBump_nonneg n₀ hs₀ w))
            (aux_scaledBracketBump_nonneg n₁ hs₁ v)
        _ = aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
            (scaledBracketBump n₀ s₀ w * scaledBracketBump n₁ s₁ v) := by ring
    calc
      scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ v ≤
          aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
            (scaledBracketBump n₀ s₀ w * scaledBracketBump n₁ s₁ v) := hprod
      _ ≤ aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
          (scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ w +
            scaledBracketBump n₀ s₀ w * scaledBracketBump n₁ s₁ v) := by
        apply mul_le_mul_of_nonneg_left
        · exact le_add_of_nonneg_left
            (mul_nonneg (aux_scaledBracketBump_nonneg n₀ hs₀ u)
              (aux_scaledBracketBump_nonneg n₁ hs₁ w))
        · exact hCbnonneg
  · have hbranch' : 2 * |c₀| * |u| ≤ 2 * |c₁| * |v| := le_of_not_ge hbranch
    have hrel : |w| ≤ (2 * |c₁|) * |v| := by
      rw [hw]
      calc
        |c₀ * u + c₁ * v| ≤ |c₀ * u| + |c₁ * v| := abs_add_le _ _
        _ = |c₀| * |u| + |c₁| * |v| := by rw [abs_mul, abs_mul]
        _ ≤ 2 * |c₁| * |v| := by nlinarith
    have hcomp := aux_scaledBracketBump_le_of_abs_le_mul n₁ hn₁ hs₁ hA₁pos hrel
    have hlocal : max ((2 * |c₁|) ^ n₁) ((2 * |c₁|)⁻¹ ^ n₁) ≤
        aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ := by
      apply max_le
      · exact (pow_le_pow_left₀ hA₁pos.le hT₁ n₁).trans (le_max_right _ _)
      · exact (pow_le_pow_left₀ (inv_nonneg.mpr hA₁pos.le) hT₁inv n₁).trans (le_max_right _ _)
    have hprod : scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ v ≤
        aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
          (scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ w) := by
      calc
        scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ v ≤ scaledBracketBump n₀ s₀ u *
            (max ((2 * |c₁|) ^ n₁) ((2 * |c₁|)⁻¹ ^ n₁) * scaledBracketBump n₁ s₁ w) := by
          exact mul_le_mul_of_nonneg_left hcomp (aux_scaledBracketBump_nonneg n₀ hs₀ u)
        _ ≤ scaledBracketBump n₀ s₀ u *
            (aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ * scaledBracketBump n₁ s₁ w) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlocal (aux_scaledBracketBump_nonneg n₁ hs₁ w))
            (aux_scaledBracketBump_nonneg n₀ hs₀ u)
        _ = aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
            (scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ w) := by ring
    calc
      scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ v ≤
          aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
            (scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ w) := hprod
      _ ≤ aux_C_bumpTriangleNat c₀ c₁ n₀ n₁ *
          (scaledBracketBump n₀ s₀ u * scaledBracketBump n₁ s₁ w +
            scaledBracketBump n₀ s₀ w * scaledBracketBump n₁ s₁ v) := by
        apply mul_le_mul_of_nonneg_left
        · exact le_add_of_nonneg_right
            (mul_nonneg (aux_scaledBracketBump_nonneg n₀ hs₀ w)
              (aux_scaledBracketBump_nonneg n₁ hs₁ v))
        · exact hCbnonneg
end Auto
