-- Prove2me | solution 1 for Auto.aux_scaledBracketBumpReal_le_of_abs_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:15.308588+00:00
-- url     : https://prove2.me/submissions/6975300b-85a3-40c1-ba4c-4a68bc0267dc

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_cc.hex_ad.Thm_Auto_compare_brackets
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℝ) {A T s u w : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hA : 0 < A)
    (hAT : A ≤ T) (hAinvT : A⁻¹ ≤ T) (h : |w| ≤ A * |u|) :
    scaledBracketBumpReal N s u ≤ Real.rpow T N * scaledBracketBumpReal N s w := by
  have hw : 0 ≤ scaledBracketBumpReal N s w :=
    aux_scaledBracketBumpReal_nonneg N s w hs
  by_cases hAone : 1 ≤ A
  · have hcomp := compare_brackets N (lam := 1) (mu := A) (s := s) (x := u) (y := w)
      hN hs (by norm_num) hAone hAone (by simpa using h)
    have hcomp' : Real.rpow A (-N) * scaledBracketBumpReal N s u ≤
        scaledBracketBumpReal N s w := by
      simpa using hcomp
    have hB : scaledBracketBumpReal N s u ≤
        Real.rpow A N * scaledBracketBumpReal N s w := by
      calc
        scaledBracketBumpReal N s u = Real.rpow A N *
            (Real.rpow A (-N) * scaledBracketBumpReal N s u) := by
          change scaledBracketBumpReal N s u = A ^ N *
            (A ^ (-N) * scaledBracketBumpReal N s u)
          rw [← mul_assoc, ← Real.rpow_add hA]
          norm_num
        _ ≤ Real.rpow A N * scaledBracketBumpReal N s w :=
          mul_le_mul_of_nonneg_left hcomp' (Real.rpow_nonneg hA.le _)
    calc
      scaledBracketBumpReal N s u ≤ Real.rpow A N * scaledBracketBumpReal N s w := hB
      _ ≤ Real.rpow T N * scaledBracketBumpReal N s w :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA.le hAT hN.le) hw
  · have hAone' : A ≤ 1 := le_of_not_ge hAone
    have hcond : A * |w| ≤ 1 * |u| := by
      calc
        A * |w| ≤ A * (A * |u|) := mul_le_mul_of_nonneg_left h hA.le
        _ = A ^ 2 * |u| := by ring
        _ ≤ 1 * |u| := by
          gcongr
          nlinarith
    have hcomp := compare_brackets N (lam := A) (mu := 1) (s := s) (x := u) (y := w)
      hN hs hA hAone' (by norm_num) hcond
    have hB : scaledBracketBumpReal N s u ≤
        Real.rpow A (-N) * scaledBracketBumpReal N s w := by
      simpa using hcomp
    have hneg : Real.rpow A (-N) = Real.rpow A⁻¹ N := by
      change A ^ (-N) = A⁻¹ ^ N
      rw [Real.rpow_neg hA.le, Real.inv_rpow hA.le]
    calc
      scaledBracketBumpReal N s u ≤ Real.rpow A (-N) * scaledBracketBumpReal N s w := hB
      _ = Real.rpow A⁻¹ N * scaledBracketBumpReal N s w := by rw [hneg]
      _ ≤ Real.rpow T N * scaledBracketBumpReal N s w :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (inv_nonneg.mpr hA.le) hAinvT hN.le) hw
end Auto
