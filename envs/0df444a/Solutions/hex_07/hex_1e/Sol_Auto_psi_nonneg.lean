-- Prove2me | solution 1 for Auto.psi_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:50:42.738682+00:00
-- url     : https://prove2.me/submissions/8d1e5c26-1c40-4293-b7e8-73e9139b8e39

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_88.hex_5c.Thm_Auto_eta_antitone
public import Theorems.hex_d3.hex_5a.Thm_Auto_chi_nonneg

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution (x : ℝ) : 0 ≤ psi x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [psi, chi_eq_zero (by linarith), zero_mul]
  · exact mul_nonneg (chi_nonneg x) (by linarith [eta_antitone hx.le (by linarith : x ≤ 2 * x)])
end Auto
