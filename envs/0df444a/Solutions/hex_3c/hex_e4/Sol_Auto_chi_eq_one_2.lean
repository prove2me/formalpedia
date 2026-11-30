-- Prove2me | solution 2 for Auto.chi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:44:27.984291+00:00
-- url     : https://prove2.me/submissions/a31c32ee-5e50-4a46-a325-2bd7755505c2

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
theorem _root_.solution {x : ℝ} (hx : 1 / 2 ≤ x) : chi x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
end Auto
