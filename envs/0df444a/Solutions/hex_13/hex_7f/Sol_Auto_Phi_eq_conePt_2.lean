-- Prove2me | solution 2 for Auto.Phi_eq_conePt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:20:41.998224+00:00
-- url     : https://prove2.me/submissions/47aae026-d7ef-4662-8ca2-22efc8e10a27

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution (r t u : ℝ) (hr : r ≠ 0) : Phi r t u = conePt r t (u / r) := by
  unfold Phi conePt
  congr 1
  field_simp
end Auto
