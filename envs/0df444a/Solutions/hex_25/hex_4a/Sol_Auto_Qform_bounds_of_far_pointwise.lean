-- Prove2me | solution 1 for Auto.Qform_bounds_of_far_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:28:20.319659+00:00
-- url     : https://prove2.me/submissions/8f57df88-28e2-4cac-9d38-08f38cb06d32

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_c0.hex_36.Thm_Auto_Qform_Phi_sub

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {w d r t u r' t' u' : ℝ} (hw : 0 < w) (hd : 11 * w ≤ d)
    (hr : 1 ≤ r) (hr2 : r ≤ 2) (hr' : 1 ≤ r') (hr'2 : r' ≤ 2)
    (hu : |u| ≤ w ^ 2) (hu' : |u'| ≤ w ^ 2)
    (hlo : d - w ≤ |t - t'|) (hhi : |t - t'| ≤ d + w) :
    (1 / 2) * d ^ 2 ≤ -Qform (Phi r t u - Phi r' t' u')
      ∧ -Qform (Phi r t u - Phi r' t' u') ≤ 5 * d ^ 2 := by
  rw [Qform_Phi_sub]
  obtain ⟨hua, hub⟩ := abs_le.mp hu
  obtain ⟨hu'a, hu'b⟩ := abs_le.mp hu'
  have hdw : 0 < d - w := by linarith
  have habs := abs_nonneg (t - t')
  have hsqlo : (d - w) ^ 2 ≤ (t - t') ^ 2 := by
    nlinarith [sq_abs (t - t'), hlo, hdw]
  have hsqhi : (t - t') ^ 2 ≤ (d + w) ^ 2 := by
    nlinarith [sq_abs (t - t'), hhi, habs]
  have hrr : 1 ≤ r * r' := by nlinarith
  have hrr4 : r * r' ≤ 4 := by nlinarith
  have hsqnn : (0:ℝ) ≤ (t - t') ^ 2 := sq_nonneg _
  have hB : |(r - r') * (u - u')| ≤ 2 * w ^ 2 := by
    rw [abs_mul]
    have h1 : |r - r'| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |u - u'| ≤ 2 * w ^ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (r - r'), abs_nonneg (u - u'), h1, h2]
  obtain ⟨hBa, hBb⟩ := abs_le.mp hB
  have hAlo : (d - w) ^ 2 ≤ r * r' * (t - t') ^ 2 := by
    have hge : (0:ℝ) ≤ (r * r' - 1) * (t - t') ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith [hge, hsqlo]
  have hAhi : r * r' * (t - t') ^ 2 ≤ 4 * (d + w) ^ 2 := by
    nlinarith [hsqhi, hrr4, hsqnn, sq_nonneg (d + w)]
  constructor
  · nlinarith [hAlo, hBb, hd, hw]
  · nlinarith [hAhi, hBa, hd, hw]
end Auto
