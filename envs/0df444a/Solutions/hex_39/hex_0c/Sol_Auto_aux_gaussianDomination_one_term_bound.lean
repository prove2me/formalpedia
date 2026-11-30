-- Prove2me | solution 1 for Auto.aux_gaussianDomination_one_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:10.384257+00:00
-- url     : https://prove2.me/submissions/8e6f4cd7-8c3d-4c45-af82-5d889f5a6770

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4a.hex_57.Thm_Auto_aux_gaussianDomination_inv_le_exp_mul_gaussianRescale
public import Theorems.hex_a3.hex_53.Thm_Auto_aux_gaussianDomination_dyadic_weight_identity
public import Theorems.hex_d2.hex_0b.Thm_Auto_aux_gaussianDomination_dyadic_argument_bound
public import Theorems.hex_e6.hex_c8.Thm_Auto_aux_gaussianDomination_bracket_decay_at_dyadic

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N s x : ℝ) (hN : 1 < N) (hs : 0 < s)
    (m : ℕ) (hupper : |s⁻¹ * x| ≤ (2 : ℝ) ^ m)
    (hbranch : m = 0 ∨ (2 : ℝ) ^ (m - 1) < |s⁻¹ * x|) :
    scaledBracketBumpReal N s x ≤
      Real.exp Real.pi * Real.rpow 2 N *
        (Real.rpow 2 ((1 - N) * (m : ℝ)) * gaussianRescale ((2 : ℝ) ^ m * s) x) := by
  have hsInv : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
  have hpowN : 1 ≤ Real.rpow 2 N := Real.one_le_rpow (by norm_num) (by linarith)
  have ht : 0 < (2 : ℝ) ^ m * s := mul_pos (pow_pos (by norm_num) _) hs
  have harg : |(((2 : ℝ) ^ m * s)⁻¹ * x)| ≤ 1 :=
    aux_gaussianDomination_dyadic_argument_bound s x hs m hupper
  have hgauss : ((2 : ℝ) ^ m * s)⁻¹ ≤
      Real.exp Real.pi * gaussianRescale ((2 : ℝ) ^ m * s) x :=
    aux_gaussianDomination_inv_le_exp_mul_gaussianRescale ht harg
  rcases hbranch with rfl | hlow
  · have hbase : 1 ≤ 1 + |s⁻¹ * x| := by linarith [abs_nonneg (s⁻¹ * x)]
    have hbracket : (1 + |s⁻¹ * x|) ^ (-N) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
    unfold scaledBracketBumpReal
    simp only [Nat.cast_zero, mul_zero, pow_zero, one_mul]
    calc
      s⁻¹ * (1 + |s⁻¹ * x|) ^ (-N) ≤ s⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hbracket hsInv
      _ = s⁻¹ := by ring
      _ = 1 * s⁻¹ := by ring
      _ ≤ Real.rpow 2 N * s⁻¹ := mul_le_mul_of_nonneg_right hpowN hsInv
      _ ≤ Real.rpow 2 N * (Real.exp Real.pi * gaussianRescale s x) :=
        mul_le_mul_of_nonneg_left (by simpa using hgauss) (Real.rpow_nonneg (by norm_num) _)
      _ = Real.exp Real.pi * Real.rpow 2 N * gaussianRescale s x := by ring
      _ = Real.exp Real.pi * Real.rpow 2 N *
          (Real.rpow 2 (0 : ℝ) * gaussianRescale s x) := by
        norm_num [Real.rpow_zero]
  · have hm : 0 < m := by
      by_contra hm0
      have : m = 0 := Nat.eq_zero_of_not_pos hm0
      subst m
      norm_num at hlow hupper
      linarith
    have hbracket : (1 + |s⁻¹ * x|) ^ (-N) ≤
        Real.rpow 2 (-N * ((m : ℝ) - 1)) :=
      aux_gaussianDomination_bracket_decay_at_dyadic N |s⁻¹ * x| hN m hm hlow
    have hfactor : 0 ≤ Real.rpow 2 N * Real.rpow 2 ((1 - N) * (m : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
    have hidentity := aux_gaussianDomination_dyadic_weight_identity N m
    unfold scaledBracketBumpReal
    calc
      s⁻¹ * (1 + |s⁻¹ * x|) ^ (-N) ≤
          s⁻¹ * Real.rpow 2 (-N * ((m : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hbracket hsInv
      _ = (Real.rpow 2 N * Real.rpow 2 ((1 - N) * (m : ℝ)) * ((2 : ℝ) ^ m)⁻¹) * s⁻¹ := by
        rw [hidentity]
        ring
      _ = (Real.rpow 2 N * Real.rpow 2 ((1 - N) * (m : ℝ))) *
          (((2 : ℝ) ^ m * s)⁻¹) := by
        field_simp [hs.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
      _ ≤ (Real.rpow 2 N * Real.rpow 2 ((1 - N) * (m : ℝ))) *
          (Real.exp Real.pi * gaussianRescale ((2 : ℝ) ^ m * s) x) :=
        mul_le_mul_of_nonneg_left hgauss hfactor
      _ = Real.exp Real.pi * Real.rpow 2 N *
          (Real.rpow 2 ((1 - N) * (m : ℝ)) * gaussianRescale ((2 : ℝ) ^ m * s) x) := by
        ring
end Auto
